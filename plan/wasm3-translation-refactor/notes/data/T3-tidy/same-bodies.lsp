; T3 L3 and L7: every function of the idiom output before the two passes
; (share-helpers, tidy-parts in il2acl2/idiom.lisp) against the function
; that stands for it now. Both bodies are translated in the world of the
; new output (macros expanded, LET as LAMBDA), every LAMBDA is beta-reduced
; (ACL2's remove-lambdas), a CONS of two constants is written as the
; constant, and the two terms must be EQUAL as objects. A
; function that went is compared with the helper its callers now call,
; after the renaming of the header of wasm3.lisp ("Shared helpers").
; This is syntactic: no prover.
; Run from translate/, the new output certified, the old output's .lisp
; files in a directory, the renaming as an alist of strings:
;   { echo '(assign old-dir "<dir>/")'; echo '(assign shared (quote (("GONE" . "KEPT") ...)))';
;     cat <this file>; } | $ACL2 > same-bodies.out
; It prints SAME-SUMMARY and one SAME-DIFF or SAME-MISSING line per failure.
(include-book "gen/wasm-3.0-idiom/wasm3")
(program)
(set-state-ok t)
(defconst *parts*
  '("0_1-aux_vars" "0_2-aux_num" "0_3-aux_seq" "1_1-syntax_values" "1_2-syntax_types"
    "1_3-syntax_instructions" "1_4-syntax_modules" "2_0-validation_contexts"
    "2_1-validation_types" "2_2-validation_subtyping" "2_3-validation_instructions"
    "2_4-validation_modules" "3_0-numerics_relaxed" "3_1-numerics_scalar"
    "3_2-numerics_vector" "4_0-execution_configurations" "4_1-execution_values"
    "4_2-execution_types" "4_3-execution_instructions" "4_4-execution_modules"
    "5_1-binary_values" "5_2-binary_types" "5_3-binary_instructions" "5_4-binary_modules"))
(defun defuns-in (x acc)
  (cond ((atom x) acc)
        ((and (eq (car x) 'defun) (true-listp x) (<= 4 (len x)) (symbolp (cadr x))
              (symbol-listp (caddr x)))
         (cons (list (cadr x) (caddr x) (car (last x))) acc))
        ((eq (car x) 'quote) acc)
        (t (defuns-in (cdr x) (defuns-in (car x) acc)))))
(defun read-parts (dir parts acc state)
  (if (endp parts) (mv acc state)
    (mv-let (erp forms state)
      (read-file (concatenate 'string dir (car parts) ".lisp") state)
      (if erp (mv (er hard 'read-parts "cannot read ~x0" (car parts)) state)
        (read-parts dir (cdr parts) (defuns-in forms acc) state)))))
(defun rename-syms (x al)
  ;; also inside quotes: only function names and formals are renamed
  (cond ((symbolp x) (let ((b (assoc-eq x al))) (if b (cdr b) x)))
        ((atom x) x)
        (t (cons (rename-syms (car x) al) (rename-syms (cdr x) al)))))
(defun sym-alist (al)
  (if (endp al) nil
    (acons (intern$ (car (car al)) "W3S") (intern$ (cdr (car al)) "W3S") (sym-alist (cdr al)))))
(mutual-recursion
 (defun fold-cons (x)
   ;; (cons 'a 'b) as '(a . b), bottom-up: translate folds a ground CONS under
   ;; a LAMBDA and not elsewhere, so the same value can come out both ways
   (cond ((or (atom x) (eq (car x) 'quote)) x)
         (t (let ((args (fold-cons-list (cdr x))))
              (if (and (eq (car x) 'cons) (= (len args) 2)
                       (quotep (car args)) (quotep (cadr args)))
                  (list 'quote (cons (cadr (car args)) (cadr (cadr args))))
                (cons (car x) args))))))
 (defun fold-cons-list (l)
   (if (atom l) nil (cons (fold-cons (car l)) (fold-cons-list (cdr l))))))
(defun tr (x state)
  (mv-let (erp term state) (translate x t nil t 'same-bodies (w state) state)
    (mv (if erp :error (fold-cons (remove-lambdas term))) state)))
(defun compare (old new ren n-same n-id acc state)
  ;; acc: failures
  (if (endp old) (mv n-same n-id acc state)
    (let* ((f (first (car old))) (g (rename-syms f ren)) (nw (assoc-eq g new)))
      (cond ((null nw) (compare (cdr old) new ren n-same n-id (cons (list :missing f g) acc) state))
            ((not (equal (len (second (car old))) (len (second nw))))
             (compare (cdr old) new ren n-same n-id (cons (list :arity f g) acc) state))
            ((and (eq f g) (equal (third (car old)) (third nw)) (equal (second (car old)) (second nw)))
             (compare (cdr old) new ren n-same (1+ n-id) acc state))
            (t (let ((ob (rename-syms (third (car old))
                                      (append (pairlis$ (second (car old)) (second nw)) ren))))
                 (mv-let (t1 state) (tr ob state)
                   (mv-let (t2 state) (tr (third nw) state)
                     (if (and (not (eq t1 :error)) (equal t1 t2))
                         (compare (cdr old) new ren (1+ n-same) n-id acc state)
                       (compare (cdr old) new ren n-same n-id (cons (list :diff f g) acc) state))))))))))
(defun print-failures (l)
  (if (endp l) nil
    (prog2$ (cw "SAME-~x0 ~x1 ~x2~%" (first (car l)) (second (car l)) (third (car l)))
            (print-failures (cdr l)))))
(defun run (state)
  (mv-let (new state) (read-parts "gen/wasm-3.0-idiom/" *parts* nil state)
    (mv-let (old state) (read-parts (@ old-dir) *parts* nil state)
      (mv-let (n-same n-id fails state) (compare old new (sym-alist (@ shared)) 0 0 nil state)
        (prog2$ (print-failures fails)
                (prog2$ (cw "~%SAME-SUMMARY old functions ~x0, new functions ~x1, text identical ~x2, changed and equal after beta-reduction ~x3, failures ~x4~%"
                            (len old) (len new) n-id n-same (len fails))
                        (value :invisible)))))))
(in-package "W3S")
(acl2::run acl2::state)
