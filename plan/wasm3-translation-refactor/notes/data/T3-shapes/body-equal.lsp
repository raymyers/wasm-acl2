; Each function of the idiom output (gen/wasm-3.0-idiom/, package W3S)
; whose body differs from the body it had before a change of the
; translator: the two bodies are proved EQUAL as terms in the world of the
; new output, with every W3S function left uninterpreted (disabled), LEN only
; through EQUAL-LEN-CONSTANT, no induction. This checks a pass of
; il2acl2/idiom.lisp, not the semantics. Program-mode functions can't be in
; a theorem: they are listed (the official test suite checks them).
; Run from translate/, the new output certified, the old output's .lisp
; files (make gen ... GEN=<dir> with the old translator) in a directory:
;   { echo '(assign old-dir "<dir>/")'; cat <this file>; } | $ACL2 > body-equal.out
; then count "^CHECK-TRY" and "^CHECK-OK"; a TRY without an OK failed.
(set-ld-error-action (quote (:exit 1)) state)
(include-book "gen/wasm-3.0-idiom/wasm3")
(defthm equal-len-constant
  (implies (and (syntaxp (quotep n)) (natp n))
           (equal (equal (len x) n)
                  (if (zp n)
                      (atom x)
                    (and (consp x) (equal (len (cdr x)) (1- n)))))))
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
  ;; every (defun name formals ... body) inside the form x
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
        ;; the first form is the file's in-package
        (read-parts dir (cdr parts) (defuns-in forms acc) state)))))
(defun rename-syms (x al)
  (cond ((symbolp x) (let ((b (assoc-eq x al))) (if b (cdr b) x)))
        ((atom x) x)
        ((eq (car x) 'quote) x)
        (t (cons (rename-syms (car x) al) (rename-syms (cdr x) al)))))
(defun changed (new old wrld acc)
  ;; acc: (logic-changed program-changed unchanged-count new-only)
  (if (endp new) acc
    (let* ((f (first (car new))) (o (assoc-eq f old)))
      (changed (cdr new) old wrld
               (cond ((null o) (list (first acc) (second acc) (third acc) (cons f (fourth acc))))
                     ((and (equal (second o) (second (car new))) (equal (third o) (third (car new))))
                      (list (first acc) (second acc) (1+ (third acc)) (fourth acc)))
                     ((not (equal (len (second o)) (len (second (car new)))))
                      (er hard 'changed "arity of ~x0" f))
                     ((eq (symbol-class f wrld) :program)
                      (list (first acc) (cons f (second acc)) (third acc) (fourth acc)))
                     (t (list (cons (list f (third (car new))
                                          ;; the old body under the new formal names
                                          ;; (a formal renamed by the pass)
                                          (rename-syms (third o) (pairlis$ (second o) (second (car new)))))
                                    (first acc))
                              (second acc) (third acc) (fourth acc))))))))
(defun check-forms (items)
  (if (endp items) nil
    (let* ((f (first (car items))) (new (second (car items))) (old (third (car items))))
      (list* `(value-triple (cw "CHECK-TRY ~x0~%" ',f))
             `(make-event
               (er-progn
                (with-prover-time-limit 120
                 (thm (equal ,new ,old) :hints (("Goal" :do-not-induct t))))
                (value '(value-triple (cw "CHECK-OK ~x0~%" ',f)))))
             (check-forms (cdr items))))))
(defun read-both (state)
  (mv-let (new state) (read-parts "gen/wasm-3.0-idiom/" *parts* nil state)
    (mv-let (old state) (read-parts (@ old-dir) *parts* nil state)
      (value (list 'defconst '*items*
                   (list 'quote (changed new old (w state) (list nil nil 0 nil))))))))
; the files are read in their package
(in-package "W3S")
(acl2::make-event (acl2::read-both acl2::state))
(acl2::in-package "ACL2")
(value-triple (cw "~%CHECK-SUMMARY logic-changed ~x0 program-changed ~x1 unchanged ~x2 new-only ~x3~%"
                  (len (first *items*)) (len (second *items*)) (third *items*) (fourth *items*)))
(value-triple (cw "CHECK-PROGRAM ~x0~%" (second *items*)))
(logic)
; every W3S function uninterpreted, and LEN only through EQUAL-LEN-CONSTANT
(make-event
 (list 'deftheory 'w3s-definitions
       (list 'quote (let ((w (w state)))
                      (loop$ for p in w
                             when (and (eq (cadr p) 'formals)
                                       (equal (symbol-package-name (car p)) "W3S")
                                       (not (eq (symbol-class (car p) w) :program)))
                             collect (car p))))))
(in-theory (set-difference-theories (current-theory :here) (union-theories '(len) (theory 'w3s-definitions))))
(set-ignore-ok t)
(set-ld-error-action :continue state)
(set-inhibit-output-lst '(proof-tree prove event summary observation warning))
(defun skip-items (items skip)
  (cond ((endp items) nil)
        ((member-equal (symbol-name (first (car items))) skip) (skip-items (cdr items) skip))
        (t (cons (car items) (skip-items (cdr items) skip)))))
; (assign skip '("NAME" ...)) before this file leaves those functions out (a run continued)
(ld (check-forms (skip-items (first *items*) (and (boundp-global 'skip state) (@ skip)))) :ld-error-action :continue)
