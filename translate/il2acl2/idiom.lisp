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
         ((and (not ok) (gsym-p (third tm)) (open-path-p p st)
               (null (path-get :name p st)))
          (let ((q (resolve (third tm) st)))
            (if (and q (null (path-get :kind q st))
                     (path-get :name q st) (not (equal p q))
                     (or (same-root-p p q)
                         (member-equal (car p) (cdr (member-equal (car q) (st-get :roots st))))))
                (mv 1 (st-put :pinned (cons q (st-get :pinned st))
                              (path-put :kind p (list (if (same-root-p p q) :same :bang) q) st)))
              (mv 0 st))))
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
    (if (and (consp k) (member-eq (car k) '(:same :bang))) (canon (second k) st) (path-get :name p st))))

(defun leaf-path-p (p st)
  (let ((k (path-get :kind p st))) (or (null k) (member-eq (car k) '(:same :bang)))))

(defun subst-alist (aliases st)
  ;; (v . c) for each variable v bound to a position whose variable is c /= v
  (if (endp aliases) nil
    (let ((c (canon (cdr (car aliases)) st)))
      (if (and c (not (equal c (car (car aliases)))))
          (cons (cons (car (car aliases)) c) (subst-alist (cdr aliases) st))
        (subst-alist (cdr aliases) st)))))

(defun subst-gsyms (x al)
  (cond ((gsym-p x) (let ((b (assoc-equal x al))) (if b (cdr b) x)))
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
          ((and (consp k) (eq (car k) :bang)) (gsym (concatenate 'string "!" (cdr (canon p st)))))
          (t (let ((v (canon p st)))
               (if (and v (member-equal v used)) v '&))))))

(defun pat-vars (x)
  ;; the variables a pattern binds (not the !v it refers to)
  (cond ((gsym-p x) (if (and (stringp (cdr x)) (< 0 (length (cdr x))) (eql (char (cdr x) 0) #\!))
                        nil
                      (list x)))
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

(defun nest-matches (roots st used body)
  (if (endp roots) body
    (let* ((pt (pat (list (car roots)) st used))
           (vs (remove-duplicates-equal (pat-vars pt)))
           (unused (not-in vs (st-get :body-fv st))))
      (list 'case-match (car roots)
            (if unused
                (list pt (ignorable-decl unused) (nest-matches (cdr roots) st used body))
              (list pt (nest-matches (cdr roots) st used body)))))))

; The body of a function with formals FORMALS, its heads as patterns; the
; body unchanged when no formal has a shape.
(defun idiom-body (body formals)
  ;; (mv body renames): renames, (formal . name), apply to the whole function
  (mv-let (steps final) (flat-steps body)
    (let ((st (list (cons :kind nil) (cons :name nil) (cons :alias nil) (cons :pinned nil)
                    (cons :roots formals) (cons :bound formals) (cons :resid nil)
                    (cons :renames nil))))
      (mv-let (rest st) (walk steps st)
        (let ((roots (shaped-roots formals st)))
          (if (and (null roots) (null (st-get :renames st))) (mv body nil)
            (let* ((al (subst-alist (st-get :alias st) st))
                   (core-steps (subst-gsyms (append (reverse (st-get :resid st)) rest) al))
                   (fin (subst-gsyms final al))
                   (fv0 (term-fv (build-steps core-steps fin) nil nil))
                   (extra (spelled-out-binds (st-get :name st) st fv0))
                   (core (build-steps (append extra core-steps) fin))
                   (fv (term-fv core nil nil))
                   (used (append fv (repeated-names (st-get :pinned st) st)))
                   (st (st-put :body-fv fv st)))
              (mv (nest-matches roots st used core) (st-get :renames st)))))))))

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

(defun idiom-parts (parts)
  ;; parts: ((file . events) ...)
  (if (endp parts) nil
    (cons (cons (car (car parts)) (idiom-events (cdr (car parts))))
          (idiom-parts (cdr parts)))))
