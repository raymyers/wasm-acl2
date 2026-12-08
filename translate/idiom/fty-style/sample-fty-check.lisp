; Checks of sample-fty.lisp (plan/wasm3-translation-refactor T2):
;   rule 1      proved equal to the generated rule for well-typed input
;               ((instr-list-p instrs));
;   rules 2-4   tested on every list of at most four instructions from a
;               pool, against the generated rules (rule 4: its case-match
;               twin, proved equal to the generated rule in ../sample.lisp);
;   rules 8, 10 (program mode) tested against the twins on ../sample.lisp's
;               cases.
;
; This book includes T1's bridge (each FTY recognizer EQUAL to the
; generated one, rewriting leaf types to the generated recognizers): the
; generated rules test those. sample-fty.lisp does not: there the same rules
; stop FTY's own reasoning (a leaf type rewritten away before a lemma about
; it applies).

(in-package "W3F")

(include-book "sample-fty")
(include-book "../fty/instr-split-spec-equal")

(deftheory fty-views
  '(instr-kind instr-num-kind instr-control-kind
    instr-num-wrap->val instr-control-wrap->val
    instr-const->numtype instr-const->num_
    instr-binop->numtype instr-binop->binop_
    instr-br_table->labelidx-star instr-br_table->labelidx instr-br->labelidx
    instr-label_%{%}%->n instr-label_%{%}%->instr-star instr-label_%{%}%->instr-star-2
    instr-control-wrap instr-br instr-list-p))

(defthm step-pure-select-true-is-generated
  (implies (instr-list-p instrs)
           (equal (step-pure-select-true instrs) (w3t::step_pure/r-select-true instrs)))
  :hints (("Goal" :in-theory (e/d (step-pure-select-true fty-views) (w3t::val-p))
           :expand ((instr-p (caddr instrs)) (instr-p (cadddr instrs))
                    (instr-num-p (caddr instrs)) (instr-control-p (cadddr instrs))))))

(defthm vals-prefix-len-is-twin
  (equal (vals-prefix-len xs) (w3i::val-prefix-len xs))
  :hints (("Goal" :in-theory (enable w3i::val-prefix-len))))

;; Rules 2-4: proofs did not finish (rule 2 over 10 minutes; rules 3 and 4
;; out of a 120 s limit, in the rewriter and in linear arithmetic). Tested
;; instead: every list of at most four instructions from a pool that hits
;; each rule's cases, against the generated rule (and rule 4's twin).

(defconst *pool*
  '((:const (:i32) 5) (:const (:i32) 0) (:const (:i64) 7)
    (:binop (:i32) (:add)) (:binop (:i64) (:add))
    (:select nil) (:br_table (0 1) 2) (:br 0) (:br 1) (:nop)
    (:label_%{%}% 1 ((:nop)) ((:const (:i32) 1) (:br 0) (:nop)))
    (:label_%{%}% 0 nil ((:br 0)))
    (:label_%{%}% 2 nil ((:const (:i32) 1) (:br 0)))))

(assert-event (instr-list-p *pool*))

(defun conses (x ys)
  (if (endp ys) nil (cons (cons x (car ys)) (conses x (cdr ys)))))

(defun extend (pool lists)
  ; every list of LISTS with an element of POOL in front
  (if (endp pool) nil (append (conses (car pool) lists) (extend (cdr pool) lists))))

(defun lists-of-len (n pool)
  ; all lists of exactly N elements of POOL
  (if (zp n) (acl2::list nil) (extend pool (lists-of-len (1- n) pool))))

(defconst *tests*
  (append (lists-of-len 1 *pool*) (lists-of-len 2 *pool*)
          (lists-of-len 3 *pool*) (lists-of-len 4 *pool*)))

(defun rule-disagreements (tests)
  ; (rule . instrs) for each test where an FTY rule and its reference differ
  (declare (xargs :mode :program))
  (if (endp tests) nil
    (let ((x (car tests)))
      (append (and (not (equal (step-pure-binop-val x) (w3t::step_pure/r-binop-val x)))
                   (acl2::list (cons 2 x)))
              (and (not (equal (step-pure-br_table-lt x) (w3t::step_pure/r-br_table-lt x)))
                   (acl2::list (cons 3 x)))
              (and (not (equal (step-pure-br-label-zero x) (w3i::step-pure-br-label-zero x)))
                   (acl2::list (cons 4 x)))
              (rule-disagreements (cdr tests))))))

(defun rule-hits (tests)
  ; how many tests each of rules 2-4 applies to: the tests reach the rules
  (declare (xargs :mode :program))
  (if (endp tests) (acl2::list 0 0 0)
    (let ((r (rule-hits (cdr tests))) (x (car tests)))
      (acl2::list (+ (first r) (if (step-pure-binop-val x) 1 0))
                  (+ (second r) (if (step-pure-br_table-lt x) 1 0))
                  (+ (third r) (if (step-pure-br-label-zero x) 1 0))))))

(assert-event (null (rule-disagreements *tests*)))
(assert-event (not (member 0 (rule-hits *tests*))))
(value-triple (cons (len *tests*) (rule-hits *tests*)))

(defun binstr-disagreements (cases)
  (declare (xargs :mode :program))
  (cond ((endp cases) nil)
        ((equal (binstr (car cases)) (w3i::binstr (car cases)))
         (binstr-disagreements (cdr cases)))
        (t (cons (car cases) (binstr-disagreements (cdr cases))))))

(assert-event (null (binstr-disagreements w3i::*binstr-cases*)))

(defun instr-ok-block-disagreements (cases)
  (declare (xargs :mode :program))
  (cond ((endp cases) nil)
        ((acl2::b* (((acl2::list c i ty) (car cases)))
           (equal (instr-ok-block c i ty) (w3i::instr-ok-block c i ty)))
         (instr-ok-block-disagreements (cdr cases)))
        (t (cons (car cases) (instr-ok-block-disagreements (cdr cases))))))

(assert-event (null (instr-ok-block-disagreements w3i::*instr-ok-block-cases*)))
