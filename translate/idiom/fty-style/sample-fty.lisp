; FTY-style versions of the sample rules that work on instructions (rules 1-4,
; 8, 10 of ../sample.lisp; plan/wasm3-translation-refactor T2), on the FTY
; types of the prototype (../fty/instr-split-spec: instr in the spec's
; families). Each is checked against its case-match twin in ../sample.lisp,
; which is itself proved equal to (or tested against) the generated function:
; rules 1-4 by a theorem under (instr-list-p instrs), rules 8 and 10 (program
; mode) by the same tests.
;
; Rules 5-7 and 9 work on the configuration, the context and val, which are
; not FTY types in this prototype (only instr's group is); they are not here.
;
; The prototype's package W3F leaves out LIST (the IL has a type list) and
; the B* binder names, hence ACL2::LIST, ACL2::UNLESS below.

(in-package "W3F")

(include-book "../fty/instr-split-spec")
(include-book "../sample")
(include-book "std/util/define" :dir :system)

; ---------------------------------------------------------------------------
; Helpers. An instruction's kind is two levels deep (family, then kind in the
; family); these test both.

(defun val? (x)
  (declare (xargs :guard t))
  (acl2::ec-call (w3t::val-p x)))

(defun num-kind? (x k)
  (declare (xargs :guard (instr-p x)))
  (and (eq (instr-kind x) :num)
       (eq (instr-num-kind (instr-num-wrap->val x)) k)))

(defun control-kind? (x k)
  (declare (xargs :guard (instr-p x)))
  (and (eq (instr-kind x) :control)
       (eq (instr-control-kind (instr-control-wrap->val x)) k)))

(defun vals-prefix-len (xs)
  ; Number of leading values of xs.
  (declare (xargs :guard t))
  (if (and (consp xs) (val? (car xs)))
      (+ 1 (vals-prefix-len (cdr xs)))
    0))

; ---------------------------------------------------------------------------
; 1. rule Step_pure/select-true:
;   val_1 val_2 (CONST I32 c) (SELECT (t*)?)  ~>  val_1
;   -- if c =/= 0

(acl2::define step-pure-select-true ((instrs instr-list-p))
  (acl2::b* (((acl2::unless (and (equal (len instrs) 4)
                                 (val? (first instrs)) (val? (second instrs))
                                 (num-kind? (third instrs) :const)
                                 (control-kind? (fourth instrs) :select)))
              nil)
             ((instr-const c) (instr-num-wrap->val (third instrs)))
             ((acl2::unless (and (equal c.numtype '(:i32)) (not (equal c.num_ 0))))
              nil))
    (acl2::list (acl2::list (first instrs)))))

; ---------------------------------------------------------------------------
; 2. rule Step_pure/binop-val:
;   (CONST nt c_1) (CONST nt c_2) (BINOP nt binop)  ~>  (CONST nt c)
;   -- if c <- $binop_(nt, binop, c_1, c_2)

(acl2::define step-pure-binop-val ((instrs instr-list-p))
  :verify-guards nil ; $binop_'s guard is not verified
  (acl2::b* (((acl2::unless (and (equal (len instrs) 3)
                                 (num-kind? (first instrs) :const)
                                 (num-kind? (second instrs) :const)
                                 (num-kind? (third instrs) :binop)))
              nil)
             ((instr-const c_1) (instr-num-wrap->val (first instrs)))
             ((instr-const c_2) (instr-num-wrap->val (second instrs)))
             ((instr-binop op) (instr-num-wrap->val (third instrs)))
             (nt c_1.numtype)
             ((acl2::unless (and (equal c_2.numtype nt) (equal op.numtype nt))) nil)
             (cs (w3t::$binop_ nt op.binop_ c_1.num_ c_2.num_))
             ((acl2::unless (consp cs)) nil))
    (acl2::list (acl2::list (acl2::list :const nt (car cs))))))

(defthm labelidx-p-of-nth
  (implies (and (labelidx-list-p l) (< (nfix i) (len l)))
           (labelidx-p (nth i l)))
  :hints (("Goal" :in-theory (enable nth len labelidx-list-p))))

; ---------------------------------------------------------------------------
; 3. rule Step_pure/br_table-lt:
;   (CONST I32 i) (BR_TABLE l* l')  ~>  (BR l*[i])
;   -- if i < |l*|

(acl2::define step-pure-br_table-lt ((instrs instr-list-p))
  (acl2::b* (((acl2::unless (and (equal (len instrs) 2)
                                 (num-kind? (first instrs) :const)
                                 (control-kind? (second instrs) :br_table)))
              nil)
             ((instr-const c) (instr-num-wrap->val (first instrs)))
             ((instr-br_table bt) (instr-control-wrap->val (second instrs)))
             ((acl2::unless (and (equal c.numtype '(:i32)) (natp c.num_)
                                 (< c.num_ (len bt.labelidx-star))))
              nil))
    (acl2::list (acl2::list (instr-control-wrap (instr-br (nth c.num_ bt.labelidx-star)))))))

(defthm instr-p-of-nth
  (implies (and (instr-list-p l) (< (nfix i) (len l)))
           (instr-p (nth i l)))
  :hints (("Goal" :in-theory (enable nth len instr-list-p))))

; Leaf types are fixtypes around generated recognizers, opaque to FTY:
; their facts are stated by hand.
(defthm natp-when-n-p
  (implies (n-p x) (natp x))
  :hints (("Goal" :in-theory (enable n-p)))
  :rule-classes (:rewrite :forward-chaining))

(defthm natp-of-instr-label->n
  (natp (instr-label_%{%}%->n x))
  :rule-classes :type-prescription)

(defthm instr-list-p-of-nthcdr
  (implies (instr-list-p x) (instr-list-p (nthcdr n x)))
  :hints (("Goal" :in-theory (enable nthcdr instr-list-p))))

; ---------------------------------------------------------------------------
; 4. rule Step_pure/br-label-zero:
;   (LABEL_ n `{instr'*} val'* val^n (BR l) instr*)  ~>  val^n instr'*
;   -- if l = 0
; As in ../sample.lisp, the BR is the first non-value: no search.

(acl2::define step-pure-br-label-zero ((instrs instr-list-p))
  (acl2::b* (((acl2::unless (and (equal (len instrs) 1)
                                 (eq (instr-kind (first instrs)) :label_%{%}%)))
              nil)
             ((instr-label_%{%}% lab) (first instrs))
             (body lab.instr-star-2)
             (k (vals-prefix-len body))
             (rest (nthcdr k body))
             ((acl2::unless (and (consp rest) (control-kind? (car rest) :br))) nil)
             ((instr-br br) (instr-control-wrap->val (car rest)))
             ((acl2::unless (and (<= lab.n k) (equal br.labelidx 0))) nil))
    (acl2::list (append (nthcdr (- k lab.n) (take k body)) lab.instr-star))))

; ---------------------------------------------------------------------------
; 8. rule Instr_ok/block (program mode, like the generated INSTR_OK group):
;   C |- BLOCK bt instr* : t_1* -> t_2*
;   -- Blocktype_ok: C |- bt : t_1* -> t_2*
;   -- Instrs_ok: {LABELS (t_2*)} ++ C |- instr* : t_1* ->_(x*) t_2*
; The type t_1* -> t_2* is not an FTY type here: case-match on it.

(defun instr-ok-block (c instr type)
  (declare (xargs :mode :program))
  (and (instr-p instr)
       (eq (instr-kind instr) :block)
       (acl2::b* (((instr-block b) instr))
         (case-match type
           ((:%->_%% t_1* nil t_2*)
            (and (true-listp t_1*) (true-listp t_2*)
                 (equal (car (w3t::blocktype_ok c b.blocktype)) type)
                 (w3t::instrs_ok (wrt::%comp (w3i::ctx :labels (acl2::list t_2*)) c)
                                 b.instr-star type)
                 (acl2::list t)))))))

; ---------------------------------------------------------------------------
; 10. Binstr, the same twelve alternatives as ../sample.lisp, building the
;     instructions with FTY constructors (program mode).

(mutual-recursion
 (defun binstrs (s)
   (declare (xargs :mode :program))
   (acl2::b* ((r (binstr s))
              ((acl2::unless (and r (< (len (cadr r)) (len s)))) (acl2::list nil s))
              ((acl2::list in rest) r)
              ((acl2::list ins rest) (binstrs rest)))
     (acl2::list (cons in ins) rest)))

 (defun binstr (s)
   (declare (xargs :mode :program))
   (if (atom s)
       nil
     (acl2::b* ((op (car s)) (s (cdr s)))
       (case op
         (#x00 (acl2::list (instr-control-wrap (instr-unreachable)) s))
         (#x01 (acl2::list (instr-control-wrap (instr-nop)) s))
         (#x1a (acl2::list (instr-control-wrap (instr-drop)) s))
         (#x1b (acl2::list (instr-control-wrap (instr-select nil)) s))
         (#x1c (acl2::b* ((r (w3t::gram/bu32 s)) ((acl2::unless r) nil)
                          ((acl2::list n s) r)
                          (r (w3i::valtypes n s)) ((acl2::unless r) nil)
                          ((acl2::list ts s) r))
                 (acl2::list (instr-control-wrap (instr-select (acl2::list ts))) s)))
         (#x02 (acl2::b* ((r (w3t::gram/bblocktype s)) ((acl2::unless r) nil)
                          ((acl2::list bt s) r)
                          ((acl2::list ins s) (binstrs s)))
                 (case-match s
                   ((#x0b . rest) (acl2::list (instr-block bt ins) rest)))))
         (#x04 (acl2::b* ((r (w3t::gram/bblocktype s)) ((acl2::unless r) nil)
                          ((acl2::list bt s) r)
                          ((acl2::list ins1 s) (binstrs s)))
                 (case-match s
                   ((#x0b . rest) (acl2::list (instr-ifelse bt ins1 nil) rest))
                   ((#x05 . after-else)
                    (acl2::b* (((acl2::list ins2 s) (binstrs after-else)))
                      (case-match s
                        ((#x0b . rest) (acl2::list (instr-ifelse bt ins1 ins2) rest))))))))
         (#x0c (acl2::b* ((r (w3t::gram/blabelidx s)))
                 (and r (acl2::list (instr-control-wrap (instr-br (car r))) (cadr r)))))
         (#x0d (acl2::b* ((r (w3t::gram/blabelidx s)))
                 (and r (acl2::list (instr-control-wrap (instr-br_if (car r))) (cadr r)))))
         (#x20 (acl2::b* ((r (w3t::gram/blocalidx s)))
                 (and r (acl2::list (instr-variable-wrap (instr-local.get (car r))) (cadr r)))))
         (#x21 (acl2::b* ((r (w3t::gram/blocalidx s)))
                 (and r (acl2::list (instr-variable-wrap (instr-local.set (car r))) (cadr r)))))
         (#x41 (acl2::b* ((r (w3t::gram/bi32 s)))
                 (and r (acl2::list (instr-num-wrap (instr-const '(:i32) (car r))) (cadr r)))))
         (#x6a (acl2::list (instr-num-wrap (instr-binop '(:i32) '(:add))) s))
         (otherwise nil))))))
