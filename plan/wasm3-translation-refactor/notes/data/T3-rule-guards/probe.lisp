; S3c probe: inversion lemmas from FTY's flextypes table, guarded copies of rules.
(in-package "ACL2")
(program)

(defun cdr-chain (n x) (if (zp n) x (list 'cdr (cdr-chain (1- n) x))))

(defun da-nth-index (body xvar)
  ;; (std::da-nth i (cdr xvar)) -> i, else nil
  (and (consp body) (eq (car body) 'std::da-nth) (natp (cadr body))
       (equal (caddr body) (list 'cdr xvar))
       (cadr body)))

(defun prod-tags (prods)
  (if (endp prods) nil
    (cons (fty::flexprod->kind (car prods)) (prod-tags (cdr prods)))))

(defun find-sum-in (pred types)
  (cond ((endp types) nil)
        ((and (fty::flexsum-p (car types)) (eq (fty::flexsum->pred (car types)) pred)) (car types))
        (t (find-sum-in pred (cdr types)))))

(defun sum-of-pred (pred tbl)
  ;; the flexsum whose pred is PRED
  (if (endp tbl) nil
    (or (let ((types (fty::flextypes->types (cdr (car tbl)))))
          (let ((hit (find-sum-in pred types))) hit))
        (sum-of-pred pred (cdr tbl)))))

(defun inv-name (pred tag i)
  (intern-in-package-of-symbol
   (concatenate 'string (symbol-name pred) "-" (symbol-name tag) "-INV" (coerce (explode-atom i 10) 'string))
   pred))

(defun join-lemmas (pred subpred tags x)
  (if (endp tags) nil
    (cons `(defthm ,(inv-name pred (car tags) 'j)
             (implies (and (,pred ,x) (equal (car ,x) ,(car tags))) (,subpred ,x))
             :rule-classes ((:forward-chaining :trigger-terms ((,pred ,x))))
             :hints (("Goal" :expand ((,pred ,x)))))
          (join-lemmas pred subpred (cdr tags) x))))

(defun field-lemmas (pred tag fields xvar x i tbl)
  (if (endp fields) nil
    (let* ((f (car fields))
           (ty (fty::flexprod-field->type f))
           (body (fty::flexprod-field->acc-body f))
           (k (da-nth-index body xvar)))
      (append
       (cond ((and ty k)
              (list `(defthm ,(inv-name pred tag i)
                       (implies (and (,pred ,x) (equal (car ,x) ,tag))
                                (,ty (car ,(cdr-chain (1+ k) x))))
                       :rule-classes ((:forward-chaining :trigger-terms ((,pred ,x))))
                       :hints (("Goal" :expand ((,pred ,x)))))))
             ((and ty (equal body xvar))
              (let ((sub (sum-of-pred ty tbl)))
                (and sub (keywordp tag)
                     (join-lemmas pred ty (prod-tags (fty::flexsum->prods sub)) x))))
             (t nil))
       (field-lemmas pred tag (cdr fields) xvar x (1+ i) tbl)))))

(defun prod-lemmas (pred prods xvar x tbl)
  (if (endp prods) nil
    (append (field-lemmas pred (fty::flexprod->kind (car prods))
                          (fty::flexprod->fields (car prods)) xvar x 0 tbl)
            (prod-lemmas pred (cdr prods) xvar x tbl))))

(defun sum-lemmas (types x tbl)
  (cond ((endp types) nil)
        ((and (fty::flexsum-p (car types)) (< 1 (len (fty::flexsum->prods (car types)))))
         (append (prod-lemmas (fty::flexsum->pred (car types)) (fty::flexsum->prods (car types))
                              (fty::flexsum->xvar (car types)) x tbl)
                 (sum-lemmas (cdr types) x tbl)))
        (t (sum-lemmas (cdr types) x tbl))))

(defun all-sum-lemmas (tbl x full)
  (if (endp tbl) nil
    (append (sum-lemmas (fty::flextypes->types (cdr (car tbl))) x full)
            (all-sum-lemmas (cdr tbl) x full))))

(defun wrap-try (evs)
  (if (endp evs) nil
    (cons `(make-event '(:or (with-prover-step-limit 200000 ,(car evs))
                             (value-triple (cons :inv-failed ',(cadr (car evs))))))
          (wrap-try (cdr evs)))))

; guarded copies
(defun g-name (fn) (intern-in-package-of-symbol (concatenate 'string "G-" (symbol-name fn)) fn))

(defun guard-conj (formals preds)
  (if (or (endp formals) (endp preds)) nil
    (append (and (car preds) (list (list (car preds) (car formals))))
            (guard-conj (cdr formals) (cdr preds)))))

(defun guarded-copy-ev (fn preds wrld)
  (let ((formals (getpropc fn 'formals nil wrld))
        (body (getpropc fn 'unnormalized-body nil wrld)))
    `(make-event
      '(:or (with-prover-step-limit 200000
              (progn (defun ,(g-name fn) ,formals
                       (declare (ignorable ,@formals)
                                (xargs :guard (and ,@(guard-conj formals preds)) :verify-guards nil))
                       ,body)
                     (verify-guards ,(g-name fn))
                     (value-triple (cons :ok ',fn))))
            (value-triple (cons :failed ',fn))))))
