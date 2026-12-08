; Idiomatic hand-written versions of ten generated WASM 3.0 functions, each
; proved equal to the generated function (logic mode) or tested against it
; on examples (the two generated functions in program mode). The question is
; what a translator could emit instead of today's output; see NOTES.md.
;
; Conventions kept from the generated code, so that each version is a drop-in
; replacement and the theorems are plain EQUALs:
;   - the same data: constructors are keyword-tagged lists, (:CONST (:I32) 5);
;   - a rule returns (LIST result) when it applies and NIL when not (a result
;     can be NIL itself, e.g. the empty instruction sequence);
;   - a grammar returns (LIST value rest-of-input) or NIL.
; Constructor and relation names keep the generated (mangled) spellings, such
; as :LABEL_%{%}% and :%->_%%; a translator could rename them, but that would
; change the data, so it is out of scope here.

(in-package "W3I")

(include-book "../gen/wasm-3.0/wasm3")
(include-book "std/util/bstar" :dir :system)

; ---------------------------------------------------------------------------
; Shared helpers (the generated code has one copy of each per use site:
; STEP_PURE/MATCH41, MATCH45, STEP_READ/SPLIT/MATCH3, ... are all val-list-p).

(defun optionp (x)
  ; A SpecTec option x? is the empty list or a one-element list.
  (declare (xargs :guard t))
  (or (null x) (and (consp x) (null (cdr x)))))

(defun val-prefix-len (xs)
  ; Number of leading values of the instruction list xs.
  (if (and (consp xs) (val-p (car xs)))
      (+ 1 (val-prefix-len (cdr xs)))
    0))

(defmacro ctx (&key types tags globals mems tables funcs datas elems locals
                    labels return refs recs)
  ; The context record {FIELD v ...}, unlisted fields empty.
  `(list :%rec (cons :types ,types) (cons :tags ,tags) (cons :globals ,globals)
         (cons :mems ,mems) (cons :tables ,tables) (cons :funcs ,funcs)
         (cons :datas ,datas) (cons :elems ,elems) (cons :locals ,locals)
         (cons :labels ,labels) (cons :return ,return) (cons :refs ,refs)
         (cons :recs ,recs)))

; For the proofs: the generated code states a list's shape as (LEN x) = n,
; CASE-MATCH as a chain of CONSPs; this rule turns the first into the second.
(defthm equal-len-constant
  (implies (and (syntaxp (quotep n)) (natp n))
           (equal (equal (len x) n)
                  (if (zp n)
                      (atom x)
                    (and (consp x) (equal (len (cdr x)) (1- n)))))))

(in-theory (disable len))

; ---------------------------------------------------------------------------
; 1. Flat pattern with a side condition.
;
; rule Step_pure/select-true:
;   val_1 val_2 (CONST I32 c) (SELECT (t*)?)  ~>  val_1
;   -- if c =/= 0

(defun step-pure-select-true (instrs)
  (case-match instrs
    ((val_1 val_2 (:const (:i32) c) (:select t*?))
     (and (val-p val_1) (val-p val_2) (optionp t*?)
          (not (equal c 0))
          (list (list val_1))))))

(defthm step-pure-select-true-is-generated
  (equal (step-pure-select-true instrs)
         (w3t::step_pure/r-select-true instrs))
  :hints (("Goal" :in-theory (disable val-p $binop_))))

; ---------------------------------------------------------------------------
; 2. A variable repeated in the pattern (nt three times), and a premise that
;    picks an element of a function's result (c <- $binop_(...)): the
;    generated code takes the first; so does this.
;
; rule Step_pure/binop-val:
;   (CONST nt c_1) (CONST nt c_2) (BINOP nt binop)  ~>  (CONST nt c)
;   -- if c <- $binop_(nt, binop, c_1, c_2)

(defun step-pure-binop-val (instrs)
  (case-match instrs
    (((:const nt c_1) (:const nt c_2) (:binop nt binop))
     (b* ((cs ($binop_ nt binop c_1 c_2)))
       (and (consp cs)
            (list (list (list :const nt (car cs)))))))))

(defthm step-pure-binop-val-is-generated
  (equal (step-pure-binop-val instrs)
         (w3t::step_pure/r-binop-val instrs))
  :hints (("Goal" :in-theory (disable val-p $binop_))))

; ---------------------------------------------------------------------------
; 3. List indexing.
;
; rule Step_pure/br_table-lt:
;   (CONST I32 i) (BR_TABLE l* l')  ~>  (BR l*[i])
;   -- if i < |l*|

(defun step-pure-br_table-lt (instrs)
  (case-match instrs
    (((:const (:i32) i) (:br_table l* &))
     (and (true-listp l*)
          (< i (len l*))
          (list (list (list :br (nth i l*))))))))

(defthm step-pure-br_table-lt-is-generated
  (equal (step-pure-br_table-lt instrs)
         (w3t::step_pure/r-br_table-lt instrs)))

; ---------------------------------------------------------------------------
; 4. A sequence split. The generated code searches the split point of
;    val'* val^n (BR l) instr* (STEP_PURE/SEARCH51, from the first BR on).
;    Values are never BR, so the BR is the first non-value and there is
;    nothing to search.
;
; rule Step_pure/br-label-zero:
;   (LABEL_ n `{instr'*} val'* val^n (BR l) instr*)  ~>  val^n instr'*
;   -- if l = 0

(defun step-pure-br-label-zero (instrs)
  (case-match instrs
    (((:label_%{%}% n instr-prime* body))
     (b* ((k (val-prefix-len body))
          (rest (nthcdr k body)))
       (case-match rest
         (((:br l) . instr*)
          (and (true-listp body) (true-listp instr*) (true-listp instr-prime*)
               (natp n) (<= n k)
               (equal l 0)
               (list (append (nthcdr (- k n) (take k body))
                             instr-prime*)))))))))

; Proved equal to the generated rule at the end of the book: the one proof
; here that needs lemmas (about the search), 27 of them.

; ---------------------------------------------------------------------------
; 5. Reading the state. The generated code has two versions of every
;    relation: the check (configuration and result given) and the /SPLIT
;    variant that computes the result. This is the latter; the check is
;    derivable from it.
;
; rule Step_read/local.get:
;   z; (LOCAL.GET x)  ~>  val
;   -- if $local(z, x) = val

(defun step-read-local.get (config)
  (case-match config
    ((:|%;%| z ((:local.get x)))
     (b* ((val? ($local z x)))
       (and (consp val?)
            (list (list (car val?))))))))

(defthm step-read-local.get-is-generated
  (equal (step-read-local.get config)
         (w3t::step_read/split/r-local.get config)))

; ---------------------------------------------------------------------------
; 6. Updating the state.
;
; rule Step/local.set:
;   z; val (LOCAL.SET x)  ~>  $with_local(z, x, val); eps

(defun step-local.set (config)
  (case-match config
    ((:|%;%| z (val (:local.set x)))
     (and (val-p val)
          (list (list :|%;%| ($with_local z x val) nil))))))

(defthm step-local.set-is-generated
  (equal (step-local.set config)
         (w3t::step/r-local.set config)))

; ---------------------------------------------------------------------------
; 7. A typing rule (check relation: context, instruction and type given).
;    x occurs in the instruction and in the type, t in the type and the
;    context: !x and !vt match the value already bound.
;
; rule Instr_ok/local.set:
;   C |- LOCAL.SET x : t ->_(x) eps
;   -- if C.LOCALS[x] = init t

(defun instr-ok-local.set (c instr type)
  (case-match instr
    ((:local.set x)
     (case-match type
       ((:%->_%% (vt) (!x) nil)
        (b* ((locals (%get-field c :locals))
             (lt (nth x locals)))
          (and (< x (len locals))
               (case-match lt
                 ((& !vt) (list t))))))))))

(defthm instr-ok-local.set-is-generated
  (equal (instr-ok-local.set c instr type)
         (w3t::instr_ok/r-local.set c instr type)))

; ---------------------------------------------------------------------------
; 8. Premises that call relations, one under an extended context. The
;    generated rule also checks at run time that the recursive call is on
;    smaller arguments (its termination argument, %SIZE of the whole
;    context at every call); instr* is part of the instruction, so the
;    check always holds and is left out here. Program mode, like the
;    generated INSTR_OK group: tested at the end of the book.
;    (x* is [] by the IL patch listed in wasm3.lisp.)
;
; rule Instr_ok/block:
;   C |- BLOCK bt instr* : t_1* -> t_2*
;   -- Blocktype_ok: C |- bt : t_1* -> t_2*
;   -- Instrs_ok: {LABELS (t_2*)} ++ C |- instr* : t_1* ->_(x*) t_2*

(defun instr-ok-block (c instr type)
  (declare (xargs :mode :program))
  (case-match instr
    ((:block bt instr*)
     (case-match type
       ((:%->_%% t_1* nil t_2*)
        (and (true-listp instr*) (true-listp t_1*) (true-listp t_2*)
             (equal (car (blocktype_ok c bt)) type)
             (instrs_ok (%comp (ctx :labels (list t_2*)) c) instr* type)
             (list t)))))))

; ---------------------------------------------------------------------------
; 9. A function with several clauses, two of them on subtypes (Inn, Fnn,
;    Vnn), which the IL turns into recognizer tests. The result type is
;    val? (an option).
;
; def $default_(Inn) = (CONST Inn 0)
; def $default_(Fnn) = (CONST Fnn $fzero($size(Fnn)))
; def $default_(Vnn) = (VCONST Vnn 0)
; def $default_(REF NULL ht) = REF.NULL_ADDR
; def $default_(REF ht) = eps

(defun default_ (vt)
  (cond ((inn-p vt) (list (list :const vt 0)))
        ((fnn-p vt) (list (list :const vt ($fzero ($size vt)))))
        ((vnn-p vt) (list (list :vconst vt 0)))
        (t (case-match vt
             ((:ref ((:null) . &) &) (list (list :ref.null_addr)))
             (& nil)))))

(defthm default_-is-generated
  (equal (default_ vt)
         (w3t::$default_ vt)))

; ---------------------------------------------------------------------------
; 10. The binary decoder, a dozen of the 498 alternatives of Binstr. The
;     generated GRAM/BINSTR tries the alternatives one after the other; its
;     body is a chain 498 deep. Here: one CASE on the opcode byte, which is
;     the same function wherever no two alternatives start with the same
;     byte. 0x04 has two (if without and with else): they stay in order.
;
; grammar Binstr : instr =
;   | 0x00 => UNREACHABLE              | 0x01 => NOP
;   | 0x1A => DROP                     | 0x1B => SELECT
;   | 0x1C t*:Blist(Bvaltype) => SELECT t*
;   | 0x02 bt:Bblocktype (in:Binstr)* 0x0B => BLOCK bt in*
;   | 0x04 bt:Bblocktype (in:Binstr)* 0x0B => IF bt in* ELSE eps
;   | 0x04 bt:Bblocktype (in_1:Binstr)* 0x05 (in_2:Binstr)* 0x0B
;       => IF bt in_1* ELSE in_2*
;   | 0x0C l:Blabelidx => BR l         | 0x0D l:Blabelidx => BR_IF l
;   | 0x20 x:Blocalidx => LOCAL.GET x  | 0x21 x:Blocalidx => LOCAL.SET x
;   | 0x41 i:Bi32 => CONST I32 i       | 0x6A => BINOP I32 ADD
;
; Program mode, like the generated decoder. A logic-mode version needs the
; fact that every grammar consumes input (as the generated code checks at
; run time); see NOTES.md.

(defun valtypes (n s)
  ; t^n:Bvaltype
  (declare (xargs :mode :program))
  (if (zp n)
      (list nil s)
    (b* ((r (gram/bvaltype s))
         ((unless r) nil)
         ((list vt rest) r)
         (r2 (valtypes (- n 1) rest))
         ((unless r2) nil)
         ((list vts rest) r2))
      (list (cons vt vts) rest))))

(mutual-recursion
 (defun binstrs (s)
   ; (in:Binstr)*: as many as parse, as the generated REP functions do.
   (declare (xargs :mode :program))
   (b* ((r (binstr s))
        ((unless (and r (< (len (cadr r)) (len s)))) (list nil s))
        ((list in rest) r)
        ((list ins rest) (binstrs rest)))
     (list (cons in ins) rest)))

 (defun binstr (s)
   (declare (xargs :mode :program))
   (if (atom s)
       nil
     (b* ((op (car s)) (s (cdr s)))
       (case op
         (#x00 (list '(:unreachable) s))
         (#x01 (list '(:nop) s))
         (#x1a (list '(:drop) s))
         (#x1b (list '(:select nil) s))
         (#x1c (b* ((r (gram/bu32 s)) ((unless r) nil)  ; Blist: u32 count, then items
                    ((list n s) r)
                    (r (valtypes n s)) ((unless r) nil)
                    ((list ts s) r))
                 (list (list :select (list ts)) s)))
         (#x02 (b* ((r (gram/bblocktype s)) ((unless r) nil)
                    ((list bt s) r)
                    ((list ins s) (binstrs s)))
                 (case-match s
                   ((#x0b . rest) (list (list :block bt ins) rest)))))
         (#x04 (b* ((r (gram/bblocktype s)) ((unless r) nil)
                    ((list bt s) r)
                    ((list ins1 s) (binstrs s)))
                 (case-match s
                   ((#x0b . rest) (list (list :ifelse bt ins1 nil) rest))
                   ((#x05 . after-else)
                    (b* (((list ins2 s) (binstrs after-else)))
                      (case-match s
                        ((#x0b . rest) (list (list :ifelse bt ins1 ins2) rest))))))))
         (#x0c (b* ((r (gram/blabelidx s))) (and r (list (list :br (car r)) (cadr r)))))
         (#x0d (b* ((r (gram/blabelidx s))) (and r (list (list :br_if (car r)) (cadr r)))))
         (#x20 (b* ((r (gram/blocalidx s))) (and r (list (list :local.get (car r)) (cadr r)))))
         (#x21 (b* ((r (gram/blocalidx s))) (and r (list (list :local.set (car r)) (cadr r)))))
         (#x41 (b* ((r (gram/bi32 s))) (and r (list (list :const '(:i32) (car r)) (cadr r)))))
         (#x6a (list '(:binop (:i32) (:add)) s))
         (otherwise nil))))))

; ===========================================================================
; Tests of the two program-mode functions against the generated ones.

(defconst *binstr-cases*
  '((#x00) (#x01 7) (#x1a) (#x1b) (#x1c #x01 #x7f) (#x1c #x02 #x7f #x7e 5) (#x1c #x02 #x7f)
    (#x02 #x40 #x01 #x41 #x05 #x6a #x0b 99) (#x02 #x40 #x0b) (#x02 #x40 #x01)
    (#x02 #x7f #x02 #x40 #x00 #x0b #x41 #x01 #x0b)
    (#x04 #x7f #x01 #x05 #x00 #x0b) (#x04 #x40 #x01 #x0b) (#x04 #x40 #x05 #x0b) (#x04 #x40 #x05)
    (#x04 #x40 #x04 #x40 #x01 #x05 #x1a #x0b #x05 #x0b)
    (#x0c #x00) (#x0d #x03) (#x0d #x83 #x01) (#x20 #x05) (#x21 #x80 #x80 #x04)
    (#x41 #x7f) (#x41 #xff #xff #xff #xff #x07)
    (#x6a #x6a) () (#x0b)))

(defun binstr-disagreements (cases)
  (declare (xargs :mode :program))
  (cond ((endp cases) nil)
        ((equal (binstr (car cases)) (w3t::gram/binstr (car cases)))
         (binstr-disagreements (cdr cases)))
        (t (cons (car cases) (binstr-disagreements (cdr cases))))))

(assert-event (null (binstr-disagreements *binstr-cases*)))

(defconst *instr-ok-block-cases*
  ; (context instruction type); positive and negative cases.
  (let ((c0 (ctx))
        (c1 (ctx :locals '((:set (:i32))) :labels '(((:i64)))))
        (c2 (ctx :locals '(((:set) (:i32))) :labels '(nil)))
        (i32 '(:i32)) (i64 '(:i64)))
    `((,c0 (:block (:_result nil) ((:nop))) (:%->_%% nil nil nil))
      (,c0 (:block (:_result (,i32)) ((:const ,i32 1))) (:%->_%% nil nil (,i32)))
      (,c0 (:block (:_result (,i32)) ((:const ,i64 1))) (:%->_%% nil nil (,i32)))
      (,c0 (:block (:_result (,i32)) ((:const ,i32 1))) (:%->_%% nil nil (,i64)))
      (,c0 (:block (:_result (,i32)) ((:unreachable))) (:%->_%% nil nil (,i32)))
      (,c0 (:block (:_result (,i32)) ((:const ,i32 1) (:br 0))) (:%->_%% nil nil (,i32)))
      (,c0 (:block (:_result (,i32)) ((:br 1))) (:%->_%% nil nil (,i32)))
      (,c1 (:block (:_result nil) ((:br 1))) (:%->_%% nil nil nil))
      (,c1 (:block (:_result nil) ((:nop))) (:%->_%% nil (0) nil))
      (,c1 (:loop (:_result nil) ((:nop))) (:%->_%% nil nil nil))
      (,c2 (:block (:_result (,i32)) ((:local.get 0))) (:%->_%% nil nil (,i32)))
      (,c2 (:block (:_result nil) ((:br 1))) (:%->_%% nil nil nil))
      (,c2 (:block (:_result nil) ((:block (:_result nil) ((:br 2))))) (:%->_%% nil nil nil))
      (,c2 (:block (:_result nil) ((:block (:_result nil) ((:br 3))))) (:%->_%% nil nil nil))
      (,c2 (:block (:_result nil) ((:const ,i32 7) (:local.set 0))) (:%->_%% nil nil nil))
      (,c2 (:block (:_result nil) ((:local.set 0))) (:%->_%% nil nil nil)))))

(defun instr-ok-block-disagreements (cases)
  (declare (xargs :mode :program))
  (cond ((endp cases) nil)
        ((b* (((list c i ty) (car cases)))
           (equal (instr-ok-block c i ty) (w3t::instr_ok/r-block c i ty)))
         (instr-ok-block-disagreements (cdr cases)))
        (t (cons (car cases) (instr-ok-block-disagreements (cdr cases))))))

(assert-event (null (instr-ok-block-disagreements *instr-ok-block-cases*)))

; The cases are not all trivial: some type-check, some do not.
(assert-event (equal (b* (((list c i ty) (nth 1 *instr-ok-block-cases*)))
                       (instr-ok-block c i ty))
                     '(t)))

; ===========================================================================
; Step_pure/br-label-zero (4.) equals the generated rule.
;
; The generated rule calls STEP_PURE/SEARCH51, which tries the split points
; k from %TAG-LO (one past the first BR) to |body|. At each k it checks
; that body[0..k-1) is val'* val^n (two runs of values) and body[k-1] is
; (BR 0). With j the number of leading values of body (VAL-PREFIX-LEN):
;   B1  a split point other than j+1 fails (before it, body[k-1] is a value,
;       not a BR; after it, body[j], not a value, is inside val'* val^n);
;   B2  at j+1 the check is the idiomatic one;
;   E1, E2  so the search is the check at j+1, if it reaches j+1;
;   and %TAG-LO is j+1 whenever body[j] is a BR.

(defthm val-p-not-br
  (implies (val-p x) (not (equal (car x) :br)))
  :rule-classes :forward-chaining)

(defun vals-p (x)
  (if (atom x) (null x) (and (val-p (car x)) (vals-p (cdr x)))))

; The generated helpers, in shared terms.
(defthm match41-is-vals-p
  (equal (w3t::step_pure/match41 s) (if (vals-p s) (list (list s)) nil)))
(defthm match45-is-vals-p
  (equal (w3t::step_pure/match45 s) (if (vals-p s) (list (list s)) nil)))
(defthm iter50-is-true-list-fix
  (equal (w3t::step_pure/iter50 x) (true-list-fix x)))

(in-theory (disable val-p))

(defthm val-p-nil (not (val-p nil)) :hints (("Goal" :in-theory (enable val-p))))
(defthm len-of-take (equal (len (take n x)) (nfix n)) :hints (("Goal" :in-theory (enable len))))
(defthm vpl-<=-len (<= (val-prefix-len x) (len x))
  :rule-classes :linear :hints (("Goal" :in-theory (enable len))))
(defthm vals-p-of-take
  (implies (natp m) (equal (vals-p (take m x)) (<= m (val-prefix-len x)))))
(defthm vpl-of-nthcdr
  (implies (and (natp m) (<= m (val-prefix-len x)))
           (equal (val-prefix-len (nthcdr m x)) (- (val-prefix-len x) m))))
(defthm nthcdr-of-take
  (implies (and (natp m) (natp n) (<= m n))
           (equal (nthcdr m (take n x)) (take (- n m) (nthcdr m x)))))
(defthm take-of-take
  (implies (and (natp m) (natp n) (<= m n))
           (equal (take m (take n x)) (take m x))))
(defthm val-p-nth-in-prefix
  (implies (and (natp i) (< i (val-prefix-len x))) (val-p (nth i x))))

(include-book "arithmetic/top" :dir :system)
(include-book "std/lists/take" :dir :system)
(include-book "std/lists/nthcdr" :dir :system)

(defthm nth-of-take-below
  (implies (and (natp i) (natp k) (< i k))
           (equal (nth i (take k x)) (nth i x))))

(defthm br-not-in-prefix
  (implies (and (natp i) (< i (val-prefix-len x)))
           (not (equal (car (nth i x)) :br)))
  :hints (("Goal" :use (val-p-nth-in-prefix (:instance val-p-not-br (x (nth i x)))))))

(defthm integerp-from-difference
  (implies (and (integerp k) (acl2-numberp n) (integerp (+ -1 k (- n))))
           (integerp n))
  :hints (("Goal" :use ((:instance (:theorem (implies (and (integerp a) (integerp b))
                                                      (integerp (+ a b))))
                                   (a (+ -1 k)) (b (- (+ -1 k (- n)))))))))

(defthm integerp-from-difference-2
  (implies (and (integerp a) (acl2-numberp n) (integerp (+ (- n) a)))
           (integerp n))
  :hints (("Goal" :use ((:instance (:theorem (implies (and (integerp a) (integerp b))
                                                      (integerp (+ a b))))
                                   (a a) (b (- (+ (- n) a))))))))

(defthm vpl-of-take
  (implies (and (natp m) (<= m (val-prefix-len x)))
           (equal (val-prefix-len (take m x)) m))
  :hints (("Goal" :in-theory (enable val-prefix-len take))))

(defthm search51-past-hi
  (implies (< hi k) (not (w3t::step_pure/search51 k lo hi body n ip)))
  :hints (("Goal" :expand ((w3t::step_pure/search51 k lo hi body n ip)))))

; B1
(defthm search51-one-point-off-the-prefix
  (implies (and (natp k) (natp lo) (<= lo k) (<= k (len body)) (true-listp body)
                (not (equal k (+ 1 (val-prefix-len body)))))
           (not (w3t::step_pure/search51 k lo k body n ip)))
  :hints (("Goal" :do-not-induct t
                  :expand ((w3t::step_pure/search51 k lo k body n ip)
                           (w3t::step_pure/search51 (+ 1 k) lo k body n ip)))))

; B2
(defthm search51-one-point-at-the-prefix
  (implies (and (natp lo) (<= lo (+ 1 (val-prefix-len body)))
                (< (val-prefix-len body) (len body)) (true-listp body) (true-listp ip))
           (equal (w3t::step_pure/search51 (+ 1 (val-prefix-len body)) lo
                                           (+ 1 (val-prefix-len body)) body n ip)
                  (b* ((j (val-prefix-len body))
                       (e (nth j body)))
                    (case-match e
                      ((:br 0) (and (natp n) (<= n j)
                                    (list (append (nthcdr (- j n) (take j body)) ip))))
                      (& nil)))))
  :hints (("Goal" :do-not-induct t
                  :in-theory (disable val-prefix-len vals-p nth nthcdr take)
                  :use ((:instance integerp-from-difference-2 (a (val-prefix-len body))))
                  :expand ((w3t::step_pure/search51 (+ 1 (val-prefix-len body)) lo
                                                    (+ 1 (val-prefix-len body)) body n ip)
                           (w3t::step_pure/search51 (+ 2 (val-prefix-len body)) lo
                                                    (+ 1 (val-prefix-len body)) body n ip)))))

(defthm search51-unroll
  (implies (and (natp k) (natp lo) (natp hi) (<= lo k) (<= k hi))
           (equal (w3t::step_pure/search51 k lo hi body n ip)
                  (or (w3t::step_pure/search51 k lo k body n ip)
                      (w3t::step_pure/search51 (+ 1 k) lo hi body n ip))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
                  :in-theory (union-theories '(search51-past-hi natp) (theory 'minimal-theory))
                  :expand ((w3t::step_pure/search51 k lo hi body n ip)
                           (w3t::step_pure/search51 k lo k body n ip)))))

; E1
(defthm search51-nothing-after-the-prefix
  (implies (and (natp k) (natp lo) (natp hi) (<= lo k) (<= hi (len body)) (true-listp body)
                (< (+ 1 (val-prefix-len body)) k))
           (not (w3t::step_pure/search51 k lo hi body n ip)))
  :hints (("Goal" :induct (w3t::step_pure/search51 k lo hi body n ip)
                  :in-theory (disable (:definition w3t::step_pure/search51)
                                      search51-one-point-at-the-prefix
                                      val-prefix-len vals-p nth nthcdr take))
          ("Subgoal *1/2" :use (search51-unroll))))

(defun count-up (k hi)
  (declare (xargs :measure (nfix (- (+ 1 (nfix hi)) (nfix k)))))
  (if (and (natp k) (natp hi) (<= k hi)) (count-up (+ 1 k) hi) t))

; E2
(defthm search51-skips-to-the-prefix
  (implies (and (natp k) (natp lo) (natp hi) (<= lo k) (<= hi (len body)) (true-listp body)
                (< k (+ 1 (val-prefix-len body))))
           (equal (w3t::step_pure/search51 k lo hi body n ip)
                  (w3t::step_pure/search51 (+ 1 (val-prefix-len body)) lo hi body n ip)))
  :hints (("Goal" :induct (count-up k hi)
                  :in-theory (disable (:definition w3t::step_pure/search51)
                                      search51-one-point-at-the-prefix
                                      val-prefix-len vals-p nth nthcdr take))
          ("Subgoal *1/1" :cases ((equal (+ 1 k) (+ 1 (val-prefix-len body)))))
          ("Subgoal *1/1.2" :use (search51-unroll))
          ("Subgoal *1/1.1" :use (search51-unroll))))

(defthm tag-lo1-at-the-prefix
  (implies (and (natp i) (equal (car (nth (val-prefix-len x) x)) :br))
           (equal (wrt::%tag-lo1 :br 1 x i) (+ 1 i (val-prefix-len x))))
  :hints (("Goal" :induct (wrt::%tag-lo1 :br 1 x i)
                  :in-theory (enable val-prefix-len nth))
          ("Subgoal *1/2" :use ((:instance val-p-not-br (x (car x)))))))

(defthm natp-of-tag-lo1
  (implies (and (natp i) (natp off)) (natp (wrt::%tag-lo1 tag off x i)))
  :hints (("Goal" :in-theory (enable wrt::%tag-lo1)))
  :rule-classes :type-prescription)

(defthm search51-stops-at-the-prefix
  (implies (and (natp lo) (natp hi) (<= lo (+ 1 (val-prefix-len body)))
                (< (+ 1 (val-prefix-len body)) hi) (<= hi (len body)) (true-listp body))
           (equal (w3t::step_pure/search51 (+ 1 (val-prefix-len body)) lo hi body n ip)
                  (w3t::step_pure/search51 (+ 1 (val-prefix-len body)) lo
                                           (+ 1 (val-prefix-len body)) body n ip)))
  :hints (("Goal" :in-theory (disable (:definition w3t::step_pure/search51)
                                      search51-one-point-at-the-prefix
                                      val-prefix-len vals-p nth nthcdr take)
                  :use ((:instance search51-unroll (k (+ 1 (val-prefix-len body))))))))

(defthm search51-from-tag-lo
  (implies (and (natp lo) (true-listp body) (true-listp ip))
           (equal (w3t::step_pure/search51 lo lo (len body) body n ip)
                  (b* ((j1 (+ 1 (val-prefix-len body))))
                    (and (<= lo j1) (<= j1 (len body))
                         (w3t::step_pure/search51 j1 lo j1 body n ip)))))
  :hints (("Goal" :in-theory (disable (:definition w3t::step_pure/search51)
                                      search51-one-point-at-the-prefix
                                      search51-skips-to-the-prefix search51-stops-at-the-prefix
                                      val-prefix-len vals-p nth nthcdr take)
                  :cases ((< lo (+ 1 (val-prefix-len body)))
                          (equal lo (+ 1 (val-prefix-len body))))
                  :use ((:instance search51-skips-to-the-prefix (k lo) (hi (len body)))
                        (:instance search51-stops-at-the-prefix (hi (len body)))))))

(defthm step-pure-br-label-zero-is-generated
  (equal (step-pure-br-label-zero instrs)
         (w3t::step_pure/r-br-label-zero instrs))
  :hints (("Goal" :in-theory (disable (:definition w3t::step_pure/search51)
                                      val-prefix-len vals-p nth nthcdr take wrt::%tag-lo1))))
