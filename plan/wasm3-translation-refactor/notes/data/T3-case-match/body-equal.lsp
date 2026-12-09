; Each function of the idiom output (W3S, gen/wasm-3.0-idiom/wasm3) whose
; body the CASE-MATCH pass changed, against today's function of the same
; name (W3T, gen/wasm-3.0/wasm3): the two bodies are proved EQUAL as terms,
; with every function they call left uninterpreted (the W3S definitions
; disabled, LEN only through EQUAL-LEN-CONSTANT, no induction). This checks
; the pass itself (plan/wasm3-translation-refactor T3 S3), not the
; semantics. Program-mode functions can't be in a theorem: they are counted,
; and the official test suite checks them (S5).
; Run from translate/, both books certified:
;   acl2 < ../plan/wasm3-translation-refactor/notes/data/T3-case-match/body-equal.lsp > body-equal.out
; then count "^CHECK-TRY" and "^CHECK-OK"; a TRY without an OK failed.
(set-ld-error-action (quote (:exit 1)) state)
(ld "package.lsp")
(include-book "gen/wasm-3.0/wasm3")
(include-book "gen/wasm-3.0-idiom/wasm3")
(defthm equal-len-constant
  (implies (and (syntaxp (quotep n)) (natp n))
           (equal (equal (len x) n)
                  (if (zp n)
                      (atom x)
                    (and (consp x) (equal (len (cdr x)) (1- n)))))))
(program)
(set-state-ok t)
(defun to-w3s (x)
  (cond ((and (symbolp x) (equal (symbol-package-name x) "W3S")) x)
        ((and (symbolp x) (equal (symbol-package-name x) "W3T")) (intern$ (symbol-name x) "W3S"))
        ((atom x) x)
        ((eq (car x) 'quote) x)
        (t (cons (to-w3s (car x)) (to-w3s (cdr x))))))
(defun rename-syms (x al)
  (cond ((symbolp x) (let ((b (assoc-eq x al))) (if b (cdr b) x)))
        ((atom x) x)
        ((eq (car x) 'quote) x)
        (t (cons (rename-syms (car x) al) (rename-syms (cdr x) al)))))
(defun w3s-fns (names wrld acc)
  ;; (logic-changed program-changed unchanged-count)
  ;; The pass renames a formal that the body binds whole to a spec variable
  ;; (C^U for %A0); the new body is compared with today's under today's
  ;; formal names (the new names occur nowhere else in the new body).
  (if (endp names) acc
    (let* ((f (car names))
           (g (intern$ (symbol-name f) "W3T"))
           (old (getpropc g 'unnormalized-body nil wrld))
           (new (rename-syms (getpropc f 'unnormalized-body nil wrld)
                             (pairlis$ (formals f wrld)
                                       (to-w3s (and (function-symbolp g wrld) (formals g wrld)))))))
      (w3s-fns (cdr names) wrld
               (cond ((or (null new) (null old)
                          (and (equal new (to-w3s old))
                               (equal (formals f wrld) (to-w3s (formals g wrld)))))
                      (list (first acc) (second acc) (1+ (third acc))))
                     ((eq (symbol-class f wrld) :program) (list (first acc) (cons f (second acc)) (third acc)))
                     (t (list (cons (list f new (to-w3s old)) (first acc)) (second acc) (third acc))))))))
(defun w3s-defuns (wrld acc)
  ;; every function symbol in package W3S
  (cond ((endp wrld) acc)
        ((and (eq (cadr (car wrld)) 'formals)
              (symbolp (car (car wrld)))
              (equal (symbol-package-name (car (car wrld))) "W3S")
              (not (member-eq (car (car wrld)) acc)))
         (w3s-defuns (cdr wrld) (cons (car (car wrld)) acc)))
        (t (w3s-defuns (cdr wrld) acc))))
(defun check-forms (items)
  (if (endp items) nil
    (let* ((f (first (car items))) (new (second (car items))) (old (third (car items))))
      (list* `(value-triple (cw "CHECK-TRY ~x0~%" ',f))
             `(make-event
               (er-progn
                (with-prover-time-limit 60
                 (thm (equal ,new ,old) :hints (("Goal" :do-not-induct t))))
                (value '(value-triple (cw "CHECK-OK ~x0~%" ',f)))))
             (check-forms (cdr items))))))
(make-event (list (quote defconst) (quote *items*) (list (quote quote) (w3s-fns (w3s-defuns (w state) nil) (w state) (list nil nil 0)))))
(value-triple (cw "~%CHECK-SUMMARY logic-changed ~x0 program-changed ~x1 unchanged ~x2~%"
                  (len (first *items*)) (len (second *items*)) (third *items*)))
(value-triple (cw "CHECK-PROGRAM ~x0~%" (second *items*)))
(defun class-diffs (names wrld)
  ;; functions whose defun-mode or guard status differs from today's twin
  (if (endp names) nil
    (let* ((f (car names)) (g (intern$ (symbol-name f) "W3T")))
      (if (and (function-symbolp g wrld)
               (not (equal (symbol-class f wrld) (symbol-class g wrld))))
          (cons (list f (symbol-class g wrld) (symbol-class f wrld)) (class-diffs (cdr names) wrld))
        (class-diffs (cdr names) wrld)))))
(value-triple (cw "CHECK-CLASS-DIFFS ~x0~%" (class-diffs (w3s-defuns (w state) nil) (w state))))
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
(set-ignore-ok t) ; stored bodies have lost their IGNORABLE declarations
(set-ld-error-action :continue state)
(set-inhibit-output-lst '(proof-tree prove event summary observation warning))
(ld (check-forms (first *items*)) :ld-error-action :continue)
