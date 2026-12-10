; L2 experiment: is each check rule R/R-x equal to the check derived from R/SPLIT/R-x?
(set-ld-error-action (quote (:exit 1)) state)
(include-book "gen/wasm-3.0-idiom/wasm3")
(program)
(set-state-ok t)
(defun split-twin (f wrld)
  ;; f = "REL/SPLIT/R-x": the check twin REL/R-x if it is a function
  (let* ((n (symbol-name f)) (k (search "/SPLIT/R-" n)))
    (and k (let ((c (intern-in-package-of-symbol
                     (concatenate 'string (subseq n 0 k) (subseq n (+ k 6) (length n))) f)))
             (and (not (eq (getpropc c 'formals t wrld) t)) c)))))
(defun pairs (w wrld)
  (cond ((endp w) nil)
        ((and (eq (cadr (car w)) 'formals)
              (equal (symbol-package-name (car (car w))) "W3S")
              (split-twin (car (car w)) wrld))
         (cons (list (split-twin (car (car w)) wrld) (car (car w))) (pairs (cdr w) wrld)))
        (t (pairs (cdr w) wrld))))
(defun check-forms (prs wrld)
  (if (endp prs) nil
    (let* ((c (first (car prs))) (v (second (car prs)))
           (fc (formals c wrld)) (fv (formals v wrld))
           (ok (and (equal (len fc) (1+ (len fv)))
                    (not (eq (symbol-class c wrld) :program))
                    (not (eq (symbol-class v wrld) :program)))))
      (if (not ok)
          (cons `(value-triple (cw "CHECK-SKIP ~x0 ~x1 ~x2 ~x3~%" ',c ',(len fc) ',(len fv) ',(symbol-class c wrld)))
                (check-forms (cdr prs) wrld))
        (list* `(value-triple (cw "CHECK-TRY ~x0~%" ',c))
               `(make-event
                 (er-progn
                  (with-prover-step-limit 200000 (with-prover-time-limit 20
                    (thm (equal (,c ,@fc)
                                (if (equal (,v ,@(take (len fv) fc)) (list ,(car (last fc)))) '(t) nil))
                         :hints (("Goal" :do-not-induct t :in-theory (enable ,c ,v))))))
                  (value '(value-triple (cw "CHECK-OK ~x0~%" ',c)))))
               (check-forms (cdr prs) wrld))))))
(make-event (list 'defconst '*pairs* (list 'quote (remove-duplicates-equal (pairs (w state) (w state))))))
(value-triple (cw "PAIRS ~x0~%" (len *pairs*)))
(logic)
(make-event
 (list 'deftheory 'w3s-definitions
       (list 'quote (let ((w (w state)))
                      (loop$ for p in w
                             when (and (eq (cadr p) 'formals)
                                       (equal (symbol-package-name (car p)) "W3S")
                                       (not (eq (symbol-class (car p) w) :program)))
                             collect (car p))))))
(in-theory (set-difference-theories (current-theory :here) (theory 'w3s-definitions)))
(set-ignore-ok t)
(set-ld-error-action :continue state)
(set-inhibit-output-lst '(proof-tree prove event summary observation warning))
(make-event (list 'defconst '*forms* (list 'quote (check-forms *pairs* (w state)))))
(ld *forms* :ld-error-action :continue)
