; The idiom style's rule heads (plan/wasm3-translation-refactor T3 S3).
;
; With :style :idiom, every generated function whose body is a chain of
; tests and bindings (AND / LET*, as build-steps writes it) gets its leading
; shape tests on its formals as CASE-MATCH patterns. Today's code
;
;   (and (true-listp %a0) (equal (len %a0) 4)
;        (let* ((%t4 (car %a0))) (and (val-p %t4) (let* ((val_1 %t4) ...
;
; becomes
;
;   (case-match %a0
;     ((val_1 val_2 (:const (:i32) c) (:select t-star-opt))
;      (and (val-p val_1) (val-p val_2) ... (list (%rule ...)))))
;
; The pass works on the compiled events, after every other compiler pass, so
; nothing downstream reads a CASE-MATCH. It reads the body back into steps
; (the inverse of build-steps) and walks them in order:
;
;   - a shape test on a path of a formal (a formal, or CAR / CDR of a path
;     known to be a cons) goes into that formal's pattern: TRUE-LISTP with
;     LEN = n (a list of n elements), CONSP, NULL, and EQ / EQL / EQUAL with
;     a constant;
;   - EQUAL with a variable bound by the same pattern repeats that variable
;     (CASE-MATCH tests a repeated variable with EQUAL); with one bound by
;     the pattern of an earlier formal (an enclosing CASE-MATCH) it is !v;
;   - a binding of a fresh variable to a path names that position (if the
;     pattern spells the position out, the variable is bound after the
;     match to its path, or to its constant, when still used); one to
;     a whole formal renames the formal (the binding goes);
;   - any other test, and any other binding of a fresh variable, is
;     deferred: it runs after the match, in its order;
;   - a search point, or a variable bound a second time, ends the walk; the
;     rest follows the deferred steps unchanged.
;
; Why the result is the same function: the pattern tests are the same tests,
; written by CASE-MATCH (each CAR / CDR after its CONSP); the deferred tests
; and bindings are pure, so running them after the shape tests of later
; positions gives the same conjunction; and a variable named in the pattern
; has the value it had (the same path). Temporaries (%T...) that name a
; position are replaced by the pattern's variable. Checked for the 3.0
; output: plan/wasm3-translation-refactor/notes/T3-case-match.md.
;
; Since T3 L1 (notes/T3-shapes.md) the pass walks every term of a body:
;   - a computed value's shape is a CASE-MATCH on its variable, with !v for
;     a position that equals a variable bound before the match;
;   - the clauses of a function are a COND, the clauses of one CASE-MATCH,
;     or (car (or clause ...)) (see "Function clauses" below);
;   - a chain of rule results or grammar alternatives is a flat OR;
;   - a test a chain has already made is dropped.
(in-package "IL2ACL2")
(include-book "compile")
(program)

; --- Steps back from a body ---------------------------------------------

(defun gsym-list-p (l) (or (atom l) (and (gsym-p (car l)) (gsym-list-p (cdr l)))))

(defun let*-binds-ok (bs)
  (or (null bs)
      (and (consp bs) (consp (car bs)) (gsym-p (car (car bs)))
           (consp (cdr (car bs))) (null (cddr (car bs)))
           (let*-binds-ok (cdr bs)))))

(defun tests-of (ts)
  (if (endp ts) nil (cons (list :test (car ts)) (tests-of (cdr ts)))))

(defun binds-of (bs)
  (if (endp bs) nil (cons (list* :bind (car (car bs)) (cadr (car bs))) (binds-of (cdr bs)))))

(defun flat-steps (x)
  ;; (mv steps final): build-steps (steps, final) is x
  (cond ((and (consp x) (eq (car x) 'and) (true-listp x) (consp (cdr x)))
         (mv-let (st fin) (flat-steps (car (last x)))
           (mv (append (tests-of (butlast (cdr x) 1)) st) fin)))
        ((and (consp x) (eq (car x) 'let*) (true-listp x) (= (len x) 4)
              (let*-binds-ok (second x))
              (consp (third x)) (eq (car (third x)) 'declare))
         (mv-let (st fin) (flat-steps (fourth x))
           (mv (append (binds-of (second x)) st) fin)))
        (t (mv nil x))))

; --- The walk ------------------------------------------------------------
;
; State ST, an alist:
;   :kind   path -> (:cons) | (:const c) | (:same q)
;   :name   path -> variable naming the position
;   :alias  variable -> path, for every variable bound to a position
;   :pinned paths a (:same q) refers to (they stay leaves)
;   :roots  the formals;  :bound  every variable bound so far
;   :resid  deferred steps (reversed)
; A path is (formal op ...), ops CAR / CDR from the formal outward.

(defun st-get (k st) (cdr (assoc-eq k st)))
(defun st-put (k v st) (put-assoc-eq k v st))
(defun path-get (k p st) (cdr (assoc-equal p (st-get k st))))
(defun path-put (k p v st) (st-put k (put-assoc-equal p v (st-get k st)) st))

(defun temp-sym-p (v)
  (and (gsym-p v) (stringp (cdr v)) (< 0 (length (cdr v)))
       (eql (char (cdr v) 0) #\%)))

(defun resolve (x st)
  (cond ((gsym-p x)
         (cond ((assoc-equal x (st-get :alias st)) (cdr (assoc-equal x (st-get :alias st))))
               ((member-equal x (st-get :roots st)) (list x))
               (t nil)))
        ((and (consp x) (member-eq (car x) '(car cdr)) (consp (cdr x)) (null (cddr x)))
         (let ((p (resolve (second x) st)))
           (and p (equal (path-get :kind p st) '(:cons))
                (append p (list (car x))))))
        (t nil)))

; A position the pattern may still spell out: no shape yet, and not repeated
; elsewhere. A variable naming it is bound after the match if still used.
(defun open-path-p (p st)
  (and p (null (path-get :kind p st))
       (not (member-equal p (st-get :pinned st)))))

(defun const-of (c)
  ;; (mv ok value): a constant as the compiler writes it
  (cond ((and (consp c) (eq (car c) 'quote) (consp (cdr c)) (null (cddr c))) (mv t (cadr c)))
        ((or (keywordp c) (acl2-numberp c) (stringp c) (characterp c) (eq c nil) (eq c t)) (mv t c))
        (t (mv nil nil))))

(defun mark-list (p n st)
  ;; p is a proper list of n elements
  (if (zp n) (path-put :kind p (list :const nil) st)
    (mark-list (append p (list 'cdr)) (1- n) (path-put :kind p '(:cons) st))))

(defun len-test-of (step s)
  ;; n when STEP is (:test (equal (len s) n)) with n a natural number
  (and (consp step) (eq (car step) :test)
       (let ((tm (cadr step)))
         (and (consp tm) (eq (car tm) 'equal) (true-listp tm) (= (len tm) 3)
              (equal (second tm) (list 'len s))
              (natp (third tm))
              (third tm)))))

(defun same-root-p (p q) (equal (car p) (car q)))

; One test: (mv consumed st), consumed being how many steps went into the
; pattern (0: the test is deferred).
(defun walk-test (tm next st)
  (cond
   ((and (consp tm) (eq (car tm) 'true-listp) (consp (cdr tm))
         (len-test-of next (second tm))
         (open-path-p (resolve (second tm) st) st))
    (mv 2 (mark-list (resolve (second tm) st) (len-test-of next (second tm)) st)))
   ((and (consp tm) (eq (car tm) 'consp) (consp (cdr tm)) (open-path-p (resolve (second tm) st) st))
    (mv 1 (path-put :kind (resolve (second tm) st) '(:cons) st)))
   ((and (consp tm) (eq (car tm) 'null) (consp (cdr tm)) (open-path-p (resolve (second tm) st) st))
    (mv 1 (path-put :kind (resolve (second tm) st) (list :const nil) st)))
   ((and (consp tm) (member-eq (car tm) '(eq eql equal)) (true-listp tm) (= (len tm) 3))
    (mv-let (ok c) (const-of (third tm))
      (let ((p (resolve (second tm) st)))
        (cond
         ((and ok (open-path-p p st)) (mv 1 (path-put :kind p (list :const c) st)))
         ;; (equal s v), v naming a leaf of the same pattern: repeat v; of
         ;; the pattern of an earlier formal (an enclosing CASE-MATCH): !v
         ;; (the position unnamed, or named by a temporary, which v replaces)
         ((and (not ok) (gsym-p (third tm)) (open-path-p p st)
               (or (null (path-get :name p st)) (temp-sym-p (path-get :name p st))))
          (let ((q (resolve (third tm) st)))
            (cond ((and q (null (path-get :kind q st))
                        (path-get :name q st) (not (equal p q))
                        (or (same-root-p p q)
                            (member-equal (car p) (cdr (member-equal (car q) (st-get :roots st))))))
                   (mv 1 (st-put :pinned (cons q (st-get :pinned st))
                                 (path-put :kind p (list (if (same-root-p p q) :same :bang) q) st))))
                  ;; v bound before the match (a computed value's pattern): !v
                  ((and (null q) (member-equal (third tm) (st-get :outer st)))
                   (mv 1 (path-put :kind p (list :outer (third tm)) st)))
                  (t (mv 0 st)))))
         (t (mv 0 st))))))
   (t (mv 0 st))))

; One binding: (mv ok st); not ok ends the walk.
(defun walk-bind (v e st)
  (let ((p (resolve e st)))
    (cond
     ((or (null p) (not (gsym-p v)) (member-equal v (st-get :bound st))) (mv nil st))
     ;; the spec's name for a whole formal: the formal takes that name
     ;; (renamed in the whole function at the end)
     ((and (null (cdr p)) (not (temp-sym-p v)) (equal e (car p))
           (not (st-get :no-rename st))
           (not (assoc-equal e (st-get :renames st))))
      (mv t (st-put :bound (cons v (st-get :bound st))
                    (st-put :alias (acons v p (st-get :alias st))
                            (st-put :renames (acons e v (st-get :renames st)) st)))))
     ((null (cdr p))
      (mv t (st-put :bound (cons v (st-get :bound st))
                    (st-put :resid (cons (list* :bind v e) (st-get :resid st)) st))))
     (t
      (let* ((st (st-put :bound (cons v (st-get :bound st)) st))
             (w (path-get :name p st)))
        (cond
         ((null w) (mv t (st-put :alias (acons v p (st-get :alias st)) (path-put :name p v st))))
         ;; a second name for the position: the user's name wins over a temporary
         ((temp-sym-p v) (mv t (st-put :alias (acons v p (st-get :alias st)) st)))
         ((temp-sym-p w)
          (mv t (st-put :alias (acons v p (st-get :alias st)) (path-put :name p v st))))
         ;; two names of the user's: keep the binding, after the match
         (t (mv t (st-put :resid (cons (list* :bind v w) (st-get :resid st)) st)))))))))

(defun walk (steps st)
  ;; (mv rest st)
  (cond ((endp steps) (mv nil st))
        ((eq (car (car steps)) :test)
         (mv-let (k st2) (walk-test (cadr (car steps)) (and (consp (cdr steps)) (cadr steps)) st)
           (if (zp k)
               (walk (cdr steps) (st-put :resid (cons (car steps) (st-get :resid st)) st))
             (walk (nthcdr k steps) st2))))
        ((eq (car (car steps)) :bind)
         (mv-let (ok st2) (walk-bind (cadr (car steps)) (cddr (car steps)) st)
           (cond (ok (walk (cdr steps) st2))
                 ;; any other binding of a fresh variable is deferred too
                 ((and (gsym-p (cadr (car steps)))
                       (not (member-equal (cadr (car steps)) (st-get :bound st))))
                  (walk (cdr steps)
                        (st-put :bound (cons (cadr (car steps)) (st-get :bound st))
                                (st-put :resid (cons (car steps) (st-get :resid st)) st))))
                 (t (mv steps st)))))
        (t (mv steps st))))

; --- Patterns ------------------------------------------------------------

(defun canon (p st)
  ;; the variable that holds position p after the match
  (let ((k (path-get :kind p st)))
    (cond ((and (consp k) (member-eq (car k) '(:same :bang))) (canon (second k) st))
          ((and (consp k) (eq (car k) :outer)) (second k))
          (t (path-get :name p st)))))

(defun leaf-path-p (p st)
  (let ((k (path-get :kind p st))) (or (null k) (member-eq (car k) '(:same :bang :outer)))))

(defun bang-gsym-p (x)
  (and (gsym-p x) (stringp (cdr x)) (< 1 (length (cdr x))) (eql (char (cdr x) 0) #\!)))

(defun bang-of (v) (gsym (concatenate 'string "!" (cdr v))))
(defun bang-target (x) (gsym (subseq (cdr x) 1 (length (cdr x)))))

(defun subst-alist (aliases st)
  ;; (v . c) for each variable v bound to a position whose variable is c /= v
  (if (endp aliases) nil
    (let ((c (canon (cdr (car aliases)) st)))
      (if (and c (not (equal c (car (car aliases)))))
          (cons (cons (car (car aliases)) c) (subst-alist (cdr aliases) st))
        (subst-alist (cdr aliases) st)))))

(defun subst-gsyms (x al)
  (cond ((bang-gsym-p x)
         (let ((b (assoc-equal (bang-target x) al))) (if (and b (gsym-p (cdr b))) (bang-of (cdr b)) x)))
        ((gsym-p x) (let ((b (assoc-equal x al))) (if b (cdr b) x)))
        ((atom x) x)
        ((eq (car x) 'quote) x)
        (t (cons (subst-gsyms (car x) al) (subst-gsyms (cdr x) al)))))

(defun path-term-1 (ops x)
  (if (endp ops) x (path-term-1 (cdr ops) (list (car ops) x))))

(defun path-term (p) (path-term-1 (cdr p) (car p)))

(defun spelled-out-binds (names st used)
  ;; positions the pattern spells out whose variable is still used: bind it
  (if (endp names) nil
    (let* ((p (car (car names))) (v (cdr (car names))))
      (if (and (not (leaf-path-p p st)) (equal (canon p st) v) (member-equal v used))
          (cons (list* :bind v (let ((k (path-get :kind p st)))
                                 (if (eq (car k) :const) (list 'quote (second k)) (path-term p))))
                (spelled-out-binds (cdr names) st used))
        (spelled-out-binds (cdr names) st used)))))

(defun repeated-names (pinned st)
  (if (endp pinned) nil (cons (canon (car pinned) st) (repeated-names (cdr pinned) st))))

(defun const-pat (c)
  (if (or (keywordp c) (integerp c) (eq c nil) (eq c t)) c (list 'quote c)))

(defun pat (p st used)
  (let ((k (path-get :kind p st)))
    (cond ((equal k '(:cons))
           (cons (pat (append p (list 'car)) st used) (pat (append p (list 'cdr)) st used)))
          ((and (consp k) (eq (car k) :const)) (const-pat (second k)))
          ((and (consp k) (member-eq (car k) '(:bang :outer))) (bang-of (canon p st)))
          (t (let ((v (canon p st)))
               (if (and v (member-equal v used)) v '&))))))

(defun pat-vars (x)
  ;; the variables a pattern binds (not the !v it refers to)
  (cond ((gsym-p x) (if (bang-gsym-p x) nil (list x)))
        ((atom x) nil)
        ((eq (car x) 'quote) nil)
        (t (append (pat-vars (car x)) (pat-vars (cdr x))))))

(defun shaped-roots (roots st)
  (cond ((endp roots) nil)
        ((path-get :kind (list (car roots)) st) (cons (car roots) (shaped-roots (cdr roots) st)))
        (t (shaped-roots (cdr roots) st))))

(defun not-in (xs ys)
  (cond ((endp xs) nil)
        ((member-equal (car xs) ys) (not-in (cdr xs) ys))
        (t (cons (car xs) (not-in (cdr xs) ys)))))

(defun match-arm (root st used body)
  ;; a CASE-MATCH clause: the pattern of ROOT, then BODY
  (let* ((pt (pat (list root) st used))
         (vs (remove-duplicates-equal (pat-vars pt)))
         (unused (not-in vs (st-get :body-fv st))))
    (if unused (list pt (ignorable-decl unused) body) (list pt body))))

(defun nest-matches (roots st used body)
  (if (endp roots) body
    (list 'case-match (car roots)
          (match-arm (car roots) st used (nest-matches (cdr roots) st used body)))))

; --- Free variables of a term that may hold CASE-MATCH and COND ----------

(defun pat-bangs (x)
  ;; the variables a pattern refers to as !v
  (cond ((gsym-p x) (if (bang-gsym-p x) (list (bang-target x)) nil))
        ((atom x) nil)
        ((eq (car x) 'quote) nil)
        (t (append (pat-bangs (car x)) (pat-bangs (cdr x))))))

(mutual-recursion
 (defun ifv (x bound acc)
   (cond ((gsym-p x) (if (or (member-equal x bound) (member-equal x acc)) acc (append acc (list x))))
         ((atom x) acc)
         ((member-eq (car x) '(let let*)) (ifv-binds (cadr x) (cddr x) bound acc))
         ((eq (car x) 'declare) acc)
         ((eq (car x) 'quote) acc)
         ((eq (car x) 'case-match) (ifv-arms (cddr x) bound (ifv (cadr x) bound acc)))
         ((eq (car x) 'cond) (ifv-lists (cdr x) bound acc))
         (t (ifv-list (cdr x) bound acc))))
 (defun ifv-binds (binds body bound acc)
   (if (atom binds)
       (ifv-list body bound acc)
     (ifv-binds (cdr binds) body (cons (car (car binds)) bound)
                (ifv (cadr (car binds)) bound acc))))
 (defun ifv-arms (arms bound acc)
   (if (atom arms) acc
     (ifv-arms (cdr arms) bound
               (ifv-list (cdr (car arms)) (append (pat-vars (car (car arms))) bound)
                         (ifv-list (pat-bangs (car (car arms))) bound acc)))))
 (defun ifv-lists (ls bound acc)
   (if (atom ls) acc (ifv-lists (cdr ls) bound (ifv-list (car ls) bound acc))))
 (defun ifv-list (l bound acc)
   (if (atom l) acc (ifv-list (cdr l) bound (ifv (car l) bound acc)))))

; --- Matching a chain against roots ---------------------------------------

; The chain STEPS / FINAL with the shapes of ROOTS (variables bound outside
; the chain: formals, or one computed value) taken out as patterns:
; (mv shaped-roots st used core-steps final). The chain is then
;   (nest-matches shaped-roots st used <core-steps, final>).
; OUTER: the other variables bound outside the chain (a test that a
; position equals one of them is !v in the pattern).
(defun match-parts (steps final roots outer no-rename)
  (let ((st (list (cons :kind nil) (cons :name nil) (cons :alias nil) (cons :pinned nil)
                  (cons :roots roots) (cons :bound (append roots outer)) (cons :resid nil)
                  (cons :renames nil) (cons :outer outer) (cons :no-rename no-rename))))
    (mv-let (rest st) (walk steps st)
      (let* ((al (subst-alist (st-get :alias st) st))
             (core0 (subst-gsyms (append (reverse (st-get :resid st)) rest) al))
             (fin (subst-gsyms final al))
             (fv0 (ifv (build-steps core0 fin) nil nil))
             (core (append (spelled-out-binds (st-get :name st) st fv0) core0))
             (fv (ifv (build-steps core fin) nil nil))
             (used (append fv (repeated-names (st-get :pinned st) st)))
             (st (st-put :body-fv fv st)))
        (mv (shaped-roots roots st) st used core fin)))))

; Shapes of computed values (T3, "shape checks spelled out"): a binding
; (v := e) followed by shape tests on v becomes
;   (let* ((v e)) (case-match v (pattern rest)))
; The chain (reverse PRE) ++ STEPS, FIN as a term.
(defun drop-known (known v)
  ;; the tests that don't mention v
  (cond ((endp known) nil)
        ((gsym-occurs v (car known)) (drop-known (cdr known) v))
        (t (cons (car known) (drop-known (cdr known) v)))))

; KNOWN: the tests the chain has already made (a test made again is dropped).
(defun nest-computed (pre steps fin known)
  (cond ((endp steps) (build-steps (reverse pre) fin))
        ((eq (car (car steps)) :test)
         (if (member-equal (cadr (car steps)) known)
             (nest-computed pre (cdr steps) fin known)
           (nest-computed (cons (car steps) pre) (cdr steps) fin (cons (cadr (car steps)) known))))
        ((and (eq (car (car steps)) :bind) (gsym-p (cadr (car steps))))
         (let* ((v (cadr (car steps)))
                (known (drop-known known v))
                (outer (remove-equal v (ifv (build-steps (cdr steps) fin) nil nil))))
           (mv-let (roots st used core fin2) (match-parts (cdr steps) fin (list v) outer t)
             (if roots
                 (build-steps (reverse (cons (car steps) pre))
                              (nest-matches roots st used (nest-computed nil core fin2 known)))
               (nest-computed (cons (car steps) pre) (cdr steps) fin known)))))
        (t (nest-computed (cons (car steps) pre) (cdr steps) fin known))))

; --- Terms ------------------------------------------------------------------

(defun r-let-p (x)
  ;; (let ((%R c)) (declare (ignorable %R)) (if %R then rest)): (list c then rest)
  (and (true-listp x) (= (len x) 4) (eq (car x) 'let)
       (let ((b (second x)) (i (fourth x)) (r (gsym "%R")))
         (and (consp b) (null (cdr b)) (true-listp (car b)) (= (len (car b)) 2)
              (equal (car (car b)) r)
              (equal (third x) (ignorable-decl (list r)))
              (true-listp i) (= (len i) 4) (eq (car i) 'if) (equal (second i) r)
              (list (cadr (car b)) (third i) (fourth i))))))

(defun or-chain-p (x)   ; first non-NIL of results: (if %R %R rest)
  (let ((p (r-let-p x))) (and p (equal (second p) (gsym "%R")) p)))

(defun clause-chain-p (x) ; first clause that applies: (if %R (car %R) rest)
  (let ((p (r-let-p x))) (and p (equal (second p) (list 'car (gsym "%R"))) p)))

(mutual-recursion
 (defun xform (x)
   (cond ((or (atom x) (gsym-p x) (member-eq (car x) '(quote declare))) x)
         ((or-chain-p x)
          (let ((a (xform (first (or-chain-p x)))) (r (xform (third (or-chain-p x)))))
            (cond ((null r) a)
                  ((and (consp r) (eq (car r) 'or)) (list* 'or a (cdr r)))
                  (t (list 'or a r)))))
         (t (mv-let (steps fin) (flat-steps x)
              (if steps
                  (nest-computed nil (xform-steps steps) (xform fin) nil)
                (cons (if (or (atom (car x)) (gsym-p (car x))) (car x) (xform (car x)))
                      (xform-list (cdr x))))))))
 (defun xform-list (l)
   (if (atom l) l (cons (xform (car l)) (xform-list (cdr l)))))
 (defun xform-steps (steps)
   (cond ((endp steps) nil)
         ((eq (car (car steps)) :test)
          (cons (list :test (xform (cadr (car steps)))) (xform-steps (cdr steps))))
         (t (cons (list* :bind (cadr (car steps)) (xform (cddr (car steps))))
                  (xform-steps (cdr steps)))))))

; --- Function clauses -------------------------------------------------------
;
; A function with several clauses is today
;   (let ((%R clause1)) (if %R (car %R) (let ((%R clause2)) ...)))
; each clause a chain that ends in (list result). A clause becomes
;   - a COND clause when it is tests, then bindings: ((and tests) result);
;   - a CASE-MATCH clause when it is a pattern of one formal, then
;     bindings: (pattern result); consecutive ones on the same formal share
;     one CASE-MATCH, the rest of the clauses under its last clause, &;
;   - otherwise it stays wrapped, (list result) or NIL, with its heads as
;     patterns; consecutive ones are (car (or clause ...)), or today's
;     (let ((%R (or clause ...))) (if %R (car %R) rest)) before other clauses.
; A spec name for a whole formal (v := formal) is replaced by the formal; the
; formal takes the name when the clauses agree on it.

(defun alias-steps (steps formals al acc)
  ;; (mv steps al): the (v := formal) bindings taken out, as al (v . formal)
  (if (endp steps) (mv (reverse acc) al)
    (let ((s (subst-gsyms (car steps) al)))
      (if (and (eq (car s) :bind) (gsym-p (cadr s)) (not (temp-sym-p (cadr s)))
               (member-equal (cddr s) formals)
               (not (member-equal (cadr s) formals))
               (not (assoc-equal (cadr s) al)))
          (alias-steps (cdr steps) formals (acons (cadr s) (cddr s) al) acc)
        (alias-steps (cdr steps) formals al (cons s acc))))))

(defun all-binds-p (steps)
  (or (endp steps) (and (eq (car (car steps)) :bind) (all-binds-p (cdr steps)))))

(defun list1-p (x) (and (true-listp x) (= (len x) 2) (eq (car x) 'list)))

(defun clause-arm (c formals)
  ;; (mv arm aliases); arm: (:cond test value) | (:match formal clause) | (:gen term)
  (mv-let (steps fin) (flat-steps c)
    (mv-let (steps al) (alias-steps steps formals nil nil)
      (mv-let (roots st used core fin) (match-parts (xform-steps steps) (xform (subst-gsyms fin al))
                                                    formals nil t)
        (let* ((ts (take-tests core)) (after (nthcdr (len ts) core)))
          (cond ((and (list1-p fin) (null roots) (all-binds-p after))
                 (mv (list :cond (cond ((null ts) t) ((null (cdr ts)) (car ts)) (t (cons 'and ts)))
                           (build-steps after (second fin)))
                     al))
                ((and (list1-p fin) roots (null (cdr roots)) (all-binds-p core))
                 (mv (list :match (car roots)
                           (match-arm (car roots) st used (build-steps core (second fin))))
                     al))
                (t (mv (list :gen (nest-matches roots st used (nest-computed nil core fin nil))) al))))))))

(defun clause-arms (cs formals)
  ;; (mv arms aliases)
  (if (endp cs) (mv nil nil)
    (mv-let (a al) (clause-arm (car cs) formals)
      (mv-let (as als) (clause-arms (cdr cs) formals)
        (mv (cons a as) (append al als))))))

(defun take-gens (arms)
  ;; the terms of the leading (:gen term) arms
  (if (and (consp arms) (eq (car (car arms)) :gen))
      (cons (second (car arms)) (take-gens (cdr arms)))
    nil))

(defun asm-clauses (arms tail)
  (if (endp arms) tail
    (let ((a (car arms)))
      (cond
       ((eq (car a) :cond)
        (if (eq (second a) t) (third a) ; always applies: the later clauses are unreachable
          (let ((r (asm-clauses (cdr arms) tail)) (cl (list (second a) (third a))))
            (cond ((null r) (list 'cond cl))
                  ((and (consp r) (eq (car r) 'cond)) (list* 'cond cl (cdr r)))
                  (t (list 'cond cl (list t r)))))))
       ((eq (car a) :match)
        (let ((r (asm-clauses (cdr arms) tail)) (x (second a)))
          (cond ((null r) (list 'case-match x (third a)))
                ((and (consp r) (eq (car r) 'case-match) (equal (second r) x))
                 (list* 'case-match x (third a) (cddr r)))
                (t (list 'case-match x (third a) (list '& r))))))
       ;; clauses that stay wrapped: the first that applies, by OR
       (t (let* ((gs (take-gens arms))
                 (r (asm-clauses (nthcdr (len gs) arms) tail))
                 (w (if (cdr gs) (cons 'or gs) (car gs)))
                 (rv (gsym "%R")))
            (if (null r) (list 'car w)
              (list 'let (list (list rv w)) (ignorable-decl (list rv))
                    (list 'if rv (list 'car rv) r)))))))))

(defun collect-clauses (x)
  ;; (mv clauses tail)
  (let ((p (clause-chain-p x)))
    (if p
        (mv-let (cs tail) (collect-clauses (third p)) (mv (cons (first p) cs) tail))
      (mv nil x))))

(defun names-for (f al)
  (cond ((endp al) nil)
        ((equal (cdr (car al)) f) (add-to-set-equal (car (car al)) (names-for f (cdr al))))
        (t (names-for f (cdr al)))))

(defun clause-renames (formals all al body)
  ;; a formal takes the spec's name when every clause that names it agrees
  (if (endp formals) nil
    (let ((ns (names-for (car formals) al)))
      (if (and ns (null (cdr ns)) (not (member-equal (car ns) all))
               (not (gsym-occurs (car ns) body)))
          (acons (car formals) (car ns) (clause-renames (cdr formals) all al body))
        (clause-renames (cdr formals) all al body)))))

; The body of a function with formals FORMALS, in the idiom style:
; (mv body renames); renames, (formal . name), apply to the whole function.
(mutual-recursion
 (defun idiom-top (body formals no-rename)
   (cond ((clause-chain-p body)
          (mv-let (cs tail) (collect-clauses body)
            (mv-let (arms al) (clause-arms cs formals)
              (let ((new (asm-clauses arms (xform tail))))
                (mv new (and (not no-rename) (clause-renames formals formals al new)))))))
         ((and (consp body) (eq (car body) 'or) (true-listp body))
          (mv (cons 'or (idiom-top-list (cdr body) formals)) nil))
         (t (mv-let (steps fin) (flat-steps body)
              (if steps
                  (mv-let (roots st used core fin)
                    (match-parts (xform-steps steps) (xform fin) formals nil no-rename)
                    (mv (nest-matches roots st used (nest-computed nil core fin nil))
                        (st-get :renames st)))
                (mv (xform body) nil))))))
 (defun idiom-top-list (l formals)
   (if (endp l) nil
     (mv-let (b renames) (idiom-top (car l) formals t)
       (declare (ignore renames))
       (cons b (idiom-top-list (cdr l) formals))))))

(defun idiom-body (body formals) (idiom-top body formals nil))

; --- Size tests decided statically (T3 L4) -----------------------------------
;
; Before a recursive call of a relation the compiler tests at run time that
; the designated component got smaller (rec-size-check):
;   (or (< (%size (nth i (list e0 ...))) (%size (nth i F)))
;       (and (equal ... ...) (< (%size (list ...)) (%size (list F)))))
; The test goes in two cases, where its first disjunct always holds.
;
; 1. Pattern: e_i is a variable that the CASE-MATCH pattern of the formal F
;    binds strictly inside element i of F. The function is the same.
; 2. Split: e_i is let-bound to (take (- (+ 1 J) K) (nthcdr K L)), with J, K,
;    L and F formals (the search helper of a rule whose conclusion splits a
;    sequence, Step/ctxt-instrs). The slice is smaller when it is not all of
;    L and L is element i of F, which the helper cannot know, so its leading
;    test gets what its caller has established:
;      (integerp J) (<= K J) (true-listp L) (< J (len L)) (equal L (nth i F))
;    The helper so differs on arguments its caller never passes.
;
; ACL2 checks both: the test is what the measure conjecture of the call
; says, so the function is admitted without it only if it is a theorem
; there. The proofs use the %SIZE lemmas at the head of the idiom output
; (fty.lisp, size-lemmas) in the ground-zero theory that the events' wrappers
; use for termination; the first function of such an event carries the hint.
;
; ENV has (v root . ops) for a variable V a pattern binds at the path OPS
; (CAR / CDR from the root outward) of the formal ROOT, and (v :let . e) for
; a variable let-bound to E (in E, variables bound to variables resolved).

(defun pat-paths (pt root ops acc)
  (cond ((gsym-p pt) (if (bang-gsym-p pt) acc (acons pt (cons root ops) acc)))
        ((atom pt) acc)
        ((eq (car pt) 'quote) acc)
        (t (pat-paths (car pt) root (append ops (list 'car))
                      (pat-paths (cdr pt) root (append ops (list 'cdr)) acc)))))

(defun elt-path (k) (if (zp k) (list 'car) (cons 'cdr (elt-path (1- k)))))

(defun strict-prefix-p (p q)
  (cond ((endp p) (consp q))
        ((endp q) nil)
        (t (and (equal (car p) (car q)) (strict-prefix-p (cdr p) (cdr q))))))

(defun mentions-any (vs x)
  (cond ((gsym-p x) (and (member-equal x vs) t))
        ((atom x) nil)
        (t (or (mentions-any vs (car x)) (mentions-any vs (cdr x))))))

(defun unbind (vs env)
  ;; ENV without what the new bindings of VS make stale
  (cond ((endp env) nil)
        ((or (member-equal (car (car env)) vs)
             (member-equal (cadr (car env)) vs)
             (and (eq (cadr (car env)) :let) (mentions-any vs (cddr (car env)))))
         (unbind vs (cdr env)))
        (t (cons (car env) (unbind vs (cdr env))))))

(defun let-value (v env)
  (let ((b (and (gsym-p v) (assoc-equal v env))))
    (and b (eq (cadr b) :let) (cddr b))))

(defun resolve-vars (x env)
  (cond ((gsym-p x) (let ((e (let-value x env))) (if (gsym-p e) e x)))
        ((atom x) x)
        ((eq (car x) 'quote) x)
        (t (cons (resolve-vars (car x) env) (resolve-vars (cdr x) env)))))

(defun size-test-parts (x)
  ;; (i e f) of the size test X, or nil
  (and (true-listp x) (= (len x) 3) (eq (car x) 'or)
       (let ((lt (second x)) (sz (gsym "%SIZE")))
         (and (true-listp lt) (= (len lt) 3) (eq (car lt) '<)
              (let ((a (second lt)) (b (third lt)))
                (and (true-listp a) (= (len a) 2) (equal (car a) sz)
                     (true-listp b) (= (len b) 2) (equal (car b) sz)
                     (let ((na (second a)) (nb (second b)))
                       (and (true-listp na) (= (len na) 3) (eq (car na) 'nth) (natp (second na))
                            (true-listp nb) (= (len nb) 3) (eq (car nb) 'nth)
                            (equal (second nb) (second na))
                            (gsym-p (third nb))
                            (true-listp (third na)) (eq (car (third na)) 'list)
                            (< (second na) (len (cdr (third na))))
                            (gsym-p (nth (second na) (cdr (third na))))
                            (list (second na) (nth (second na) (cdr (third na))) (third nb))))))))))

(defun static-size-test (x formals env)
  ;; nil, or what lets the size test X go: (:pattern) or (:split j k l i f)
  (let ((p (size-test-parts x)))
    (and p
         (let* ((i (first p)) (e (second p)) (f (third p))
                (b (assoc-equal e env)))
           (cond ((null b) nil)
                 ((eq (cadr b) :let)
                  (let ((v (cddr b)))
                    (case-match v
                      (('take ('- ('+ 1 j) k) ('nthcdr k2 l))
                       (and (equal k k2) (gsym-p j) (gsym-p k) (gsym-p l)
                            (member-equal j formals) (member-equal k formals)
                            (member-equal l formals) (member-equal f formals)
                            (list :split j k l i f)))
                      (& nil))))
                 ((and (equal (cadr b) f) (strict-prefix-p (elt-path i) (cddr b)))
                  (list :pattern))
                 (t nil))))))

(defun let-vars (binds)
  (if (atom binds) nil (cons (car (car binds)) (let-vars (cdr binds)))))

(defun exec-req (e env)
  ;; E, resolved, applies a generated function to a prefix (take ...): the
  ;; proof of a split needs to run it on the empty prefix
  (and (true-listp e) (= (len e) 2) (gsym-p (car e))
       (let ((v (let-value (second e) env)))
         (and (consp v) (eq (car v) 'take) (list (list :exec (car e)))))))

(mutual-recursion
 (defun sst (x formals env)
   ;; (mv term reqs): X without the size tests decided statically, and why
   (cond ((or (atom x) (gsym-p x) (member-equal (car x) '(quote declare))) (mv x nil))
         ((and (eq (car x) 'case-match) (consp (cdr x)))
          (mv-let (arms d) (sst-arms (cddr x) (cadr x) formals env)
            (mv (list* 'case-match (cadr x) arms) d)))
         ((and (eq (car x) 'and) (true-listp x))
          (mv-let (ts d) (sst-tests (cdr x) formals env)
            (mv (cond ((null ts) t) ((null (cdr ts)) (car ts)) (t (cons 'and ts))) d)))
         ((and (member-equal (car x) '(let let*)) (true-listp x) (consp (cdr x)))
          (mv-let (bs d1 env1) (sst-binds (cadr x) (eq (car x) 'let*) formals env env)
            (mv-let (body d2) (sst-list (cddr x) formals env1)
              (mv (list* (car x) bs body) (union-equal d1 d2)))))
         (t (mv-let (l d) (sst-list (cdr x) formals env) (mv (cons (car x) l) d)))))
 (defun sst-tests (ts formals env)
   (if (atom ts) (mv nil nil)
     (let ((why (static-size-test (car ts) formals env)))
       (if why
           (mv-let (r d) (sst-tests (cdr ts) formals env) (mv r (add-to-set-equal why d)))
         (mv-let (a d1) (sst (car ts) formals env)
           (mv-let (r d2) (sst-tests (cdr ts) formals env)
             (mv (cons a r) (union-equal d1 d2))))))))
 (defun sst-binds (bs seq formals env0 env)
   ;; (mv bindings reqs env): ENV0 is where the values are read (ENV for LET*)
   (if (atom bs) (mv bs nil env)
     (let ((v (car (car bs))))
       (mv-let (e d1) (sst (cadr (car bs)) formals env0)
         (let* ((val0 (resolve-vars e env0))
                (val (or (let-value val0 env0) val0))
                (env1 (acons v (cons :let val) (unbind (list v) env))))
           (mv-let (r d2 env2) (sst-binds (cdr bs) seq formals (if seq env1 env0) env1)
             (mv (cons (list v e) r) (union-equal (exec-req val env0) (union-equal d1 d2)) env2)))))))
 (defun sst-arms (arms subject formals env)
   (if (atom arms) (mv arms nil)
     (let* ((arm (car arms))
            (env1 (unbind (pat-vars (car arm)) env))
            (env2 (if (member-equal subject formals)
                      (pat-paths (car arm) subject nil env1)
                    env1)))
       (mv-let (body d1) (sst-list (cdr arm) formals env2)
         (mv-let (r d2) (sst-arms (cdr arms) subject formals env)
           (mv (cons (cons (car arm) body) r) (union-equal d1 d2)))))))
 (defun sst-list (l formals env)
   (if (atom l) (mv l nil)
     (mv-let (a d1) (sst (car l) formals env)
       (mv-let (r d2) (sst-list (cdr l) formals env)
         (mv (cons a r) (union-equal d1 d2)))))))

(defun split-tests (reqs)
  (cond ((endp reqs) nil)
        ((eq (car (car reqs)) :split)
         (let* ((r (cdr (car reqs))) (j (first r)) (k (second r)) (l (third r)))
           (append (list (list 'integerp j) (list '<= k j) (list 'true-listp l)
                         (list '< j (list 'len l))
                         (list 'equal l (list 'nth (fourth r) (fifth r))))
                   (split-tests (cdr reqs)))))
        (t (split-tests (cdr reqs)))))

(defun exec-runes (reqs)
  (cond ((endp reqs) nil)
        ((eq (car (car reqs)) :exec)
         (cons (list :executable-counterpart (cadr (car reqs))) (exec-runes (cdr reqs))))
        (t (exec-runes (cdr reqs)))))

(defun only-pattern-reqs (reqs)
  (cond ((endp reqs) nil)
        ((member-eq (car (car reqs)) '(:split :exec)) (only-pattern-reqs (cdr reqs)))
        (t (cons (car reqs) (only-pattern-reqs (cdr reqs))))))

(defun sst-defun (d)
  ;; (mv defun reqs)
  (if (and (true-listp d) (<= 4 (len d)) (eq (car d) 'defun) (gsym-list-p (third d)) (true-listp (third d)))
      (mv-let (body reqs) (sst (car (last d)) (third d) nil)
        (let ((ts (split-tests reqs)))
          (cond ((null reqs) (mv d nil))
                ((null ts) (mv (append (butlast d 1) (list body)) (only-pattern-reqs reqs)))
                ((and (true-listp body) (= (len body) 4) (eq (car body) 'if)
                      (true-listp (second body)) (eq (car (second body)) 'and))
                 (mv (append (butlast d 1)
                             (list (list 'if (append (second body) ts) (third body) (fourth body))))
                     reqs))
                ;; a split with nowhere to put its tests: the tests stay
                (t (mv-let (body reqs) (sst (car (last d)) nil nil)
                     (mv (if reqs (append (butlast d 1) (list body)) d) reqs))))))
    (mv d nil)))

(defun sst-defuns (ds)
  (if (atom ds) (mv ds nil)
    (mv-let (d d1) (sst-defun (car ds))
      (mv-let (r d2) (sst-defuns (cdr ds))
        (mv (cons d r) (union-equal d1 d2))))))

(defun size-hint-decl (reqs)
  (list 'declare
        (list 'xargs :hints
              (list (list "Goal" :in-theory
                          (list 'union-theories
                                (list 'set-difference-theories
                                      (list 'theory (list 'quote 'acl2::ground-zero))
                                      (list 'quote '((:definition take) (:definition nthcdr) (:definition len))))
                                (list 'quote
                                      (append
                                       (list (gsym "%OM-O<") (gsym "%OM-O-P") (gsym "%OM3-O<") (gsym "%OM3-O-P")
                                             (list :type-prescription (gsym "%SIZE"))
                                             (gsym "%SIZE-CAR") (gsym "%SIZE-CDR")
                                             (gsym "%SIZE-SPLIT-1") (gsym "%SIZE-SPLIT-0")
                                             (gsym "%TAKE-0") (gsym "%NTHCDR-0"))
                                       (exec-runes reqs)))))))))

(defun with-size-hint (d reqs)
  ;; the hint after the formals of defun D
  (list* 'defun (second d) (third d) (size-hint-decl reqs) (cdddr d)))

(defun sst-event (ev)
  (cond ((and (consp ev) (eq (car ev) 'defun))
         (mv-let (d reqs) (sst-defun ev) (if reqs (with-size-hint d reqs) ev)))
        ((and (consp ev) (eq (car ev) 'mutual-recursion) (consp (cdr ev)))
         (mv-let (ds reqs) (sst-defuns (cdr ev))
           (if reqs (list* 'mutual-recursion (with-size-hint (car ds) reqs) (cdr ds)) ev)))
        (t ev)))

; --- Events ----------------------------------------------------------------

(defun idiom-defun (d)
  ;; (defun name formals decl... body)
  (if (and (true-listp d) (<= 4 (len d)) (true-listp (third d)) (gsym-list-p (third d)))
      (mv-let (body renames) (idiom-body (car (last d)) (third d))
        (subst-gsyms (append (butlast d 1) (list body)) renames))
    d))

(mutual-recursion
 (defun idiom-event (ev)
   (cond ((and (consp ev) (eq (car ev) 'defun)) (idiom-defun ev))
         ((and (consp ev) (eq (car ev) 'mutual-recursion))
          (cons 'mutual-recursion (idiom-events (cdr ev))))
         (t ev)))
 (defun idiom-events (evs)
   (if (endp evs) nil (cons (idiom-event (car evs)) (idiom-events (cdr evs))))))

(defun sst-events (evs)
  (if (endp evs) nil (cons (sst-event (car evs)) (sst-events (cdr evs)))))

(defun idiom-parts (parts)
  ;; parts: ((file . events) ...)
  (if (endp parts) nil
    (cons (cons (car (car parts)) (sst-events (idiom-events (cdr (car parts)))))
          (idiom-parts (cdr parts)))))

; --- Bindings that say nothing (T3 L7) ---------------------------------------
;
; The compiler binds a fresh variable for every intermediate value and
; declares all of them ignorable:
;   (let* ((%t7 (cdr %s)) (%t8 %t7) (%t9 (gram/bu32 %t8)))
;     (declare (ignorable %t7 %t8 %t9)) ...)
; Here, for LET and LET*:
; - a binding whose variable is not used goes;
; - a temporary bound to a variable is replaced by that variable;
; - a temporary whose value gets the IL's name further in, (x %t7), takes
;   that name where it is bound;
; - the IGNORABLE declarations go (every variable left is used), and of a
;   function's formals only the unused ones stay declared.
; Each is a renaming or the removal of an unused binding: the value of the
; body is the same. A substitution that a binder in between would capture
; is not made. A function with a form this pass does not know (MV-LET,
; LAMBDA) is left alone.

(defun temp-gsym-p (x)
  (and (gsym-p x) (stringp (cdr x)) (< 2 (length (cdr x)))
       (eql (char (cdr x) 0) #\%) (eql (char (cdr x) 1) #\T)
       (digit-char-p (char (cdr x) 2))))

(defun term-head-p (x) (or (atom x) (gsym-p x)))

(mutual-recursion
 (defun tfv (x)
   ;; the free variables of term X
   (cond ((gsym-p x) (list x))
         ((atom x) nil)
         ((member-equal (car x) '(quote declare)) nil)
         ((and (member-equal (car x) '(let let*)) (consp (cdr x)))
          (tfv-let (cadr x) (eq (car x) 'let*) (tfv-list (cddr x))))
         ((and (eq (car x) 'case-match) (consp (cdr x)))
          (union-equal (tfv (cadr x)) (tfv-arms (cddr x))))
         ((term-head-p (car x)) (tfv-list (cdr x)))
         (t (tfv-list x))))
 (defun tfv-list (l)
   (if (atom l) nil (union-equal (tfv (car l)) (tfv-list (cdr l)))))
 (defun tfv-let (bs seq body-fv)
   (cond ((atom bs) body-fv)
         (seq (union-equal (tfv (cadr (car bs)))
                           (remove-equal (car (car bs)) (tfv-let (cdr bs) seq body-fv))))
         (t (union-equal (tfv-list (acl2::strip-cadrs bs))
                         (set-difference-equal body-fv (strip-cars bs))))))
 (defun tfv-arms (arms)
   (if (atom arms) nil
     (union-equal (union-equal (pat-bangs (car (car arms)))
                               (set-difference-equal (tfv-list (cdr (car arms)))
                                                     (pat-vars (car (car arms)))))
                  (tfv-arms (cdr arms))))))

(mutual-recursion
 (defun subst-free (v w x)
   ;; (mv ok term): X with W for the free occurrences of variable V; not ok
   ;; when a binder of W in X would capture one
   (cond ((gsym-p x) (mv t (if (equal x v) w x)))
         ((atom x) (mv t x))
         ((member-equal (car x) '(quote declare)) (mv t x))
         ((and (member-equal (car x) '(let let*)) (consp (cdr x)))
          (mv-let (ok bs rest) (subst-free-let v w (cadr x) (eq (car x) 'let*) (strip-cars (cadr x)) (cddr x))
            (mv ok (list* (car x) bs rest))))
         ((and (eq (car x) 'case-match) (consp (cdr x)))
          (mv-let (ok1 s) (subst-free v w (cadr x))
            (mv-let (ok2 arms) (subst-free-arms v w (cddr x))
              (mv (and ok1 ok2) (list* 'case-match s arms)))))
         ((term-head-p (car x))
          (mv-let (ok l) (subst-free-list v w (cdr x)) (mv ok (cons (car x) l))))
         (t (subst-free-list v w x))))
 (defun subst-free-list (v w l)
   (if (atom l) (mv t l)
     (mv-let (ok1 a) (subst-free v w (car l))
       (mv-let (ok2 r) (subst-free-list v w (cdr l))
         (mv (and ok1 ok2) (cons a r))))))
 (defun subst-free-let (v w bs seq all-vars rest)
   ;; (mv ok bindings rest): REST is the declarations and the body
   (cond ((atom bs)
          (cond ((and (not seq) (member-equal v all-vars)) (mv t bs rest))
                ((and (not seq) (member-equal w all-vars) (member-equal v (tfv-list rest))) (mv nil bs rest))
                (t (mv-let (ok r) (subst-free-list v w rest) (mv ok bs r)))))
         (t (mv-let (ok1 e) (subst-free v w (cadr (car bs)))
              (let ((b (list (car (car bs)) e)))
                (cond ((and seq (equal (car (car bs)) v)) (mv ok1 (cons b (cdr bs)) rest))
                      ((and seq (equal (car (car bs)) w)
                            (member-equal v (tfv-let (cdr bs) t (tfv-list rest))))
                       (mv nil bs rest))
                      (t (mv-let (ok2 r rest2) (subst-free-let v w (cdr bs) seq all-vars rest)
                           (mv (and ok1 ok2) (cons b r) rest2)))))))))
 (defun subst-free-arms (v w arms)
   (if (atom arms) (mv t arms)
     (let* ((arm (car arms)) (pvs (pat-vars (car arm)))
            (pat (if (member-equal v (pat-bangs (car arm)))
                     (subst-gsyms (car arm) (list (cons v w)))
                   (car arm))))
       (mv-let (ok1 body)
         (cond ((member-equal v pvs) (mv t (cdr arm)))
               ((and (member-equal w pvs) (member-equal v (tfv-list (cdr arm)))) (mv nil (cdr arm)))
               (t (subst-free-list v w (cdr arm))))
         (mv-let (ok2 r) (subst-free-arms v w (cdr arms))
           (mv (and ok1 ok2) (cons (cons pat body) r))))))))

(mutual-recursion
 (defun find-alias (v x)
   ;; a variable N, not a temporary, that a LET or LET* in X binds to V
   (cond ((or (atom x) (gsym-p x) (member-equal (car x) '(quote declare))) nil)
         ((and (member-equal (car x) '(let let*)) (consp (cdr x)))
          (or (find-alias-binds v (cadr x)) (find-alias-list v (cddr x))))
         (t (find-alias-list v x))))
 (defun find-alias-binds (v bs)
   (cond ((atom bs) nil)
         ((and (equal (cadr (car bs)) v) (gsym-p (car (car bs))) (not (temp-gsym-p (car (car bs)))))
          (car (car bs)))
         (t (or (find-alias v (cadr (car bs))) (find-alias-binds v (cdr bs))))))
 (defun find-alias-list (v l)
   (if (atom l) nil (or (find-alias v (car l)) (find-alias-list v (cdr l))))))

(defun drop-self-binds-1 (bs)
  (cond ((atom bs) nil)
        ((equal (car (car bs)) (cadr (car bs))) (drop-self-binds-1 (cdr bs)))
        (t (cons (car bs) (drop-self-binds-1 (cdr bs))))))

(mutual-recursion
 (defun drop-self-binds (x)
   ;; X without the bindings (n n) a renaming left
   (cond ((or (atom x) (gsym-p x) (member-equal (car x) '(quote declare))) x)
         ((and (member-equal (car x) '(let let*)) (consp (cdr x)) (true-listp x))
          (let ((bs (drop-self-binds-list (drop-self-binds-1 (cadr x))))
                (rest (drop-self-binds-list (cddr x))))
            (if (and (null bs) (null (cdr rest))) (car rest) (list* (car x) bs rest))))
         (t (drop-self-binds-list x))))
 (defun drop-self-binds-list (l)
   (if (atom l) l (cons (drop-self-binds (car l)) (drop-self-binds-list (cdr l))))))

(defun only-ignorable-p (decls)
  ;; DECLS: the forms of a LET between the bindings and the body
  (or (atom decls)
      (and (consp (car decls)) (eq (car (car decls)) 'declare)
           (consp (cdr (car decls))) (null (cddr (car decls)))
           (consp (cadr (car decls))) (eq (car (cadr (car decls))) 'ignorable)
           (only-ignorable-p (cdr decls)))))

(defun subst-names (x al)
  ;; as subst-gsyms, and inside quoted lists too (the runes of a hint)
  (cond ((gsym-p x) (let ((b (assoc-equal x al))) (if b (cdr b) x)))
        ((atom x) x)
        (t (cons (subst-names (car x) al) (subst-names (cdr x) al)))))

; A temporary that holds a part of a variable, (car x), (cadr x), (nth 2 x),
; and is used once, as an argument: the part is written where it is used.

(defun part-of-var-p (e)
  (and (consp e) (true-listp e)
       (or (and (= (len e) 2) (member-eq (car e) '(car cdr cadr cddr caddr cdddr cadddr))
                (gsym-p (second e)) (not (bang-gsym-p (second e))))
           (and (= (len e) 3) (eq (car e) 'nth) (natp (second e))
                (gsym-p (third e)) (not (bang-gsym-p (third e)))))))

(defun part-var (e) (if (= (len e) 2) (second e) (third e)))

(mutual-recursion
 (defun count-uses (v x)
   ;; how often the gsym V occurs in X as a variable; 2 or more also when it
   ;; is the subject of a CASE-MATCH or a pattern refers to it (no inlining)
   (cond ((gsym-p x) (if (equal x v) 1 0))
         ((atom x) 0)
         ((member-equal (car x) '(quote declare)) 0)
         ((and (eq (car x) 'case-match) (consp (cdr x)))
          (if (equal (cadr x) v) 2 (count-uses-arms v (cddr x))))
         (t (count-uses-list v x))))
 (defun count-uses-list (v l)
   (if (atom l) 0 (+ (count-uses v (car l)) (count-uses-list v (cdr l)))))
 (defun count-uses-arms (v arms)
   (if (atom arms) 0
     (+ (if (member-equal v (pat-bangs (car (car arms)))) 2 0)
        (count-uses-list v (cdr (car arms)))
        (count-uses-arms v (cdr arms))))))

(defun inline-part (v e r)
  ;; (mv ok term): R with the part E for its one use of the temporary V
  (if (and (temp-gsym-p v) (part-of-var-p e) (= (count-uses v r) 1))
      (let ((m (gsym "%INLINE-MARK")))
        (mv-let (ok1 r1) (subst-free v (part-var e) r)   ; would a binder capture E's variable?
          (declare (ignore r1))
          (mv-let (ok2 r2) (subst-free v m r)
            (if (and ok1 ok2 (= (count-uses m r2) 1))
                (mv t (subst-names r2 (list (cons m e))))
              (mv nil r)))))
    (mv nil r)))

(defun bind-1 (seq v e r)
  ;; V bound to E around the tidied term R
  (cond ((not (member-equal v (tfv r))) r)
        ((and (temp-gsym-p v) (gsym-p e))
         (mv-let (ok r2) (subst-free v e r)
           (if ok r2 (list (if seq 'let* 'let) (list (list v e)) r))))
        ((mv-let (ok r2) (inline-part v e r) (declare (ignore r2)) ok)
         (mv-let (ok r2) (inline-part v e r) (declare (ignore ok)) r2))
        (t (let ((n (and (temp-gsym-p v) (find-alias v r))))
             (mv-let (ok r2)
               (if (and n (not (member-equal n (tfv r)))) (subst-free v n r) (mv nil r))
               (let ((v2 (if ok n v)) (r3 (if ok (drop-self-binds r2) r)))
                 (if (and seq (consp r3) (eq (car r3) 'let*) (true-listp r3) (= (len r3) 3))
                     (list 'let* (cons (list v2 e) (cadr r3)) (caddr r3))
                   (list (if seq 'let* 'let) (list (list v2 e)) r3))))))))

(defun bind-seq (bs r)
  ;; the LET* bindings BS (values tidied) around R
  (if (atom bs) r (bind-1 t (car (car bs)) (cadr (car bs)) (bind-seq (cdr bs) r))))

(defun bind-par (bs all-vars body acc)
  ;; the LET bindings BS around BODY: (mv bindings-kept body)
  (cond ((atom bs) (mv (reverse acc) body))
        ((not (member-equal (car (car bs)) (tfv body))) (bind-par (cdr bs) all-vars body acc))
        ((and (temp-gsym-p (car (car bs))) (gsym-p (cadr (car bs)))
              (not (member-equal (cadr (car bs)) all-vars)))
         (mv-let (ok b2) (subst-free (car (car bs)) (cadr (car bs)) body)
           (if ok (bind-par (cdr bs) all-vars b2 acc)
             (bind-par (cdr bs) all-vars body (cons (car bs) acc)))))
        (t (bind-par (cdr bs) all-vars body (cons (car bs) acc)))))

(defun flat-and (l)
  ;; the conjuncts L, a last conjunct that is an AND spliced in: (and a (and
  ;; b c)) and (and a b c) are the same term
  (cond ((atom l) l)
        ((and (null (cdr l)) (consp (car l)) (eq (car (car l)) 'and) (true-listp (car l)) (consp (cdr (car l))))
         (cdr (car l)))
        (t (cons (car l) (flat-and (cdr l))))))

(mutual-recursion
 (defun tidy (x)
   (cond ((or (atom x) (gsym-p x) (member-equal (car x) '(quote declare))) x)
         ((and (member-equal (car x) '(let let*)) (true-listp x) (<= 3 (len x))
               (let*-binds-ok (cadr x)) (only-ignorable-p (butlast (cddr x) 1)))
          (let ((bs (tidy-binds (cadr x))) (body (tidy (car (last x)))))
            (if (eq (car x) 'let*) (bind-seq bs body)
              (mv-let (bs2 body2) (bind-par bs (strip-cars bs) body nil)
                (if bs2 (list 'let bs2 body2) body2)))))
         ((and (eq (car x) 'case-match) (consp (cdr x)))
          (list* 'case-match (tidy (cadr x)) (tidy-arms (cddr x))))
         ((eq (car x) 'and) (let ((l (flat-and (tidy-list (cdr x))))) (if (and (consp l) (null (cdr l))) (car l) (cons 'and l))))
         ((term-head-p (car x)) (cons (car x) (tidy-list (cdr x))))
         (t (tidy-list x))))
 (defun tidy-list (l)
   (if (atom l) l (cons (tidy (car l)) (tidy-list (cdr l)))))
 (defun tidy-binds (bs)
   (if (atom bs) nil
     (cons (list (car (car bs)) (tidy (cadr (car bs)))) (tidy-binds (cdr bs)))))
 (defun tidy-arms (arms)
   (if (atom arms) arms
     (cons (cons (car (car arms)) (tidy-list (cdr (car arms)))) (tidy-arms (cdr arms))))))

(defun mentions-head (heads x)
  (cond ((or (atom x) (gsym-p x)) nil)
        ((eq (car x) 'quote) nil)
        (t (or (and (symbolp (car x)) (member-eq (car x) heads) t)
               (mentions-head heads (car x)) (mentions-head heads (cdr x))))))

(defun tidy-decls (decls unused)
  ;; the declarations of a defun, IGNORABLE for the UNUSED formals only
  (cond ((atom decls) nil)
        ((and (consp (car decls)) (eq (car (car decls)) 'declare)
              (consp (cdr (car decls))) (null (cddr (car decls)))
              (consp (cadr (car decls))) (eq (car (cadr (car decls))) 'ignorable))
         (if unused
             (cons (list 'declare (cons 'ignorable unused)) (tidy-decls (cdr decls) nil))
           (tidy-decls (cdr decls) nil)))
        (t (cons (car decls) (tidy-decls (cdr decls) unused)))))

(defun has-ignorable (decls)
  (and (consp decls)
       (or (and (consp (car decls)) (eq (car (car decls)) 'declare)
                (consp (cdr (car decls))) (consp (cadr (car decls)))
                (eq (car (cadr (car decls))) 'ignorable))
           (has-ignorable (cdr decls)))))

(defun tidy-defun (d)
  (if (and (true-listp d) (<= 4 (len d)) (eq (car d) 'defun)
           (gsym-list-p (third d)) (true-listp (third d))
           (not (mentions-head '(mv-let lambda flet b* loop$) (car (last d)))))
      (let* ((body (tidy (car (last d))))
             (decls (butlast (cdddr d) 1))
             (unused (set-difference-equal (third d) (tfv body))))
        (append (list 'defun (second d) (third d))
                (if (has-ignorable decls) (tidy-decls decls unused) decls)
                (list body)))
    d))

(defun tidy-defuns (ds) (if (atom ds) ds (cons (tidy-defun (car ds)) (tidy-defuns (cdr ds)))))

(defun tidy-event (ev)
  (cond ((and (consp ev) (eq (car ev) 'defun)) (tidy-defun ev))
        ((and (consp ev) (eq (car ev) 'mutual-recursion)) (cons 'mutual-recursion (tidy-defuns (cdr ev))))
        (t ev)))

(defun tidy-events (evs) (if (atom evs) evs (cons (tidy-event (car evs)) (tidy-events (cdr evs)))))

(defun tidy-parts (parts)
  (if (endp parts) nil
    (cons (cons (car (car parts)) (tidy-events (cdr (car parts)))) (tidy-parts (cdr parts)))))

; --- One helper per body (T3 L3) ---------------------------------------------
;
; The compiler makes a helper for every use of an iterator or of a sequence
; match: R/ITER12, R/MATCH30, ... Many are the same function under another
; name ("every element is a value" 27 times). Here a helper that is not in
; a mutual recursion and whose definition is, but for its own name and the
; numbers of its temporaries, the definition of an earlier helper, goes,
; and its callers call the earlier one. The parts are in include order, so
; the earlier one is defined wherever the later one was.

(defun digits-from (s i)
  (or (>= i (length s))
      (and (digit-char-p (char s i)) (digits-from s (1+ i)))))

(defun helper-suffix-at (s i kinds)
  (cond ((endp kinds) nil)
        ((let ((k (car kinds)))
           (and (<= (+ i (length k)) (length s))
                (equal (subseq s i (+ i (length k))) k)
                (< (+ i (length k)) (length s))
                (digits-from s (+ i (length k)))))
         t)
        (t (helper-suffix-at s i (cdr kinds)))))

(defun last-slash (s i)
  (cond ((zp i) nil)
        ((eql (char s (1- i)) #\/) i)
        (t (last-slash s (1- i)))))

(defun helper-name-p (g)
  ;; R/ITERn, R/MATCHn, ...
  (and (gsym-p g) (stringp (cdr g))
       (let ((i (last-slash (cdr g) (length (cdr g)))))
         (and i (helper-suffix-at (cdr g) i '("ITER" "MATCH" "ALL" "MAP" "UPTO" "SEARCH" "PREFIX"))))))

(defun temps-in-order (x acc)
  (cond ((temp-gsym-p x) (if (member-equal x acc) acc (cons x acc)))
        ((gsym-p x) acc)
        ((atom x) acc)
        ((eq (car x) 'quote) acc)
        (t (temps-in-order (cdr x) (temps-in-order (car x) acc)))))

(defun number-temps (ts i)
  (if (endp ts) nil
    (acons (car ts) (gsym (concatenate 'string "%T" (nat-str i))) (number-temps (cdr ts) (1+ i)))))

(defun helper-key (d)
  ;; the defun D with its name and its temporaries' numbers taken out
  (let ((d1 (subst-gsyms d (list (cons (second d) (gsym "%SELF"))))))
    (subst-gsyms d1 (number-temps (reverse (temps-in-order d1 nil)) 0))))

(defun share-events (evs seen renames acc)
  ;; (mv events seen renames)
  (if (atom evs) (mv (reverse acc) seen renames)
    (let ((ev (if renames (subst-names (car evs) renames) (car evs))))
      (if (and (consp ev) (eq (car ev) 'defun) (true-listp ev) (helper-name-p (second ev)))
          (let* ((key (helper-key ev)) (b (assoc-equal key seen)))
            (if b
                (share-events (cdr evs) seen (acons (second ev) (cdr b) renames) acc)
              (share-events (cdr evs) (acons key (second ev) seen) renames (cons ev acc))))
        (share-events (cdr evs) seen renames (cons ev acc))))))

(defun share-parts-1 (parts seen renames acc)
  (if (endp parts) (mv (reverse acc) renames)
    (mv-let (evs seen renames) (share-events (cdr (car parts)) seen renames nil)
      (share-parts-1 (cdr parts) seen renames (cons (cons (car (car parts)) evs) acc)))))

(defun share-helpers (parts)
  ;; (mv parts renames): renames is ((gone . kept) ...)
  (share-parts-1 parts nil nil nil))
