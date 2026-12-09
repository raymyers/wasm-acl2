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
