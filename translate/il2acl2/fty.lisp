; FTY types for the whole syntax, for the style :idiom
; (plan/wasm3-translation-refactor T3 S2). Moved from the prototype
; translate/idiom/fty/gen (T1), which wrote one recursive group at a time.
;
; Run after the main translator run, by `make gen SPEC=3.0 STYLE=idiom`
; (il2acl2/run-fty.lsp). Writes into the idiom output directory:
;   package-fty.lsp  the package of the FTY types (W<major>SF): ACL2's exports,
;                    the Common Lisp symbols and the standard names (B*,
;                    DEFINE, ...), minus every name the types define or use
;   syntax.lisp      the types, in IL order, after the idiom book (wasm3)
;
; Every syntax definition without parameters becomes a fixtype:
;   - a variant with tagged cases: DEFTAGSUM :layout :list;
;   - one atom-free case of several fields (a bare list): DEFPROD :layout :list;
;   - a record: a one-product DEFFLEXSUM;
;   - an alias of one of those: DEFFIXTYPE naming its functions;
;   - anything else (elided newtypes such as uN, aliases of primitives, of
;     parameterized instances or of iterations): a leaf, a fixtype around the
;     generated recognizer, with its basic fact (natp-when-u32-p, ...).
; A recursive group is one DEFTYPES when its FTY references form a cycle;
; otherwise each type is its own event, ordered. A variant named in the idiom
; config's :families entry (instr) is split into the spec's families
; (T1 option 2), with a family-free kind function NAME-FLAT-KIND.
; A list X* of a type gets one DEFLIST X-LIST, an option X? one fixtype
; X-OPT, made where first needed. Fields are named after the spec's
; variable for their type (var l : labelidx gives L-STAR for labelidx*).
;
; A field FTY cannot type (a type with arguments: num_(numtype)) is left
; untyped and checked, with the case's premises, by a :REQUIRE that the
; translator's compiler writes (CREC, CPREMS). A case with a :REQUIRE needs a
; witness, and so does a leaf: a value found by running the generated
; recognizers of today's output (package W<major>T, the target's
; :witness-pkg; same definitions as the idiom output's), on candidates built
; from the IL. Calls in the output go to the idiom output's functions.
(in-package "IL2ACL2")
(include-book "emit")
(program)
(set-state-ok t)

; Names users of the types need unqualified: a field never takes one, and
; phase 1 fails if the package would lose one.
(defconst *fty-kept-imports*
  '(list b* when unless if mv define null state and or not car cdr cons len
    nth equal let let* case cond declare xargs code-char char-code))
(defconst *fty-kept-names*
  '("LIST" "B*" "WHEN" "UNLESS" "IF" "MV" "DEFINE" "NULL" "STATE" "AND" "OR"
    "NOT" "CAR" "CDR" "CONS" "LEN" "NTH" "EQUAL" "LET" "LET*" "CASE" "COND"
    "DECLARE" "XARGS" "CODE-CHAR" "CHAR-CODE"))

(defun prefix-of-any-kept (b kept)
  ;; a kept name begins with B- (code: CODE-CHAR)
  (and (consp kept)
       (or (let ((p (concatenate 'string b "-")))
             (and (<= (length p) (length (car kept))) (equal (subseq (car kept) 0 (length p)) p)))
           (prefix-of-any-kept b (cdr kept)))))

(defun fsym (name) (cons :%fty-sym name))

; The variable FTY's events use for the whole value (their :xvar): not X,
; which is a field name (the spec's variable for indices: CALL x).
(defun xvar () (fsym "SELF"))          ; a name in the FTY package
(defun ftysym (name) (intern$ name "FTY"))         ; FTY's macros
(defun fsym-p (x) (and (consp x) (eq (car x) :%fty-sym)))

(defun apply-concat (l) (if (endp l) "" (concatenate 'string (car l) (apply-concat (cdr l)))))
(defmacro fs (&rest parts) (list 'fsym (list 'apply-concat (cons 'list parts))))

(defun typ-form (id cx) (cdr (assoc-equal id (cx-get :typ-defs cx))))

; The ACL2 name of a type without the -P: "instr" -> "INSTR".
(defun typ-base (id cx)
  (let ((p (tbl-name :typ id cx)))
    (subseq p 0 (- (length p) 2))))

; The name of a type's FTY type: its ACL2 name, with ^R when that is the
; name of a symbol the FTY package imports (null, state, table, ...), so
; that the package keeps ACL2's NULL and STATE (cx :fty-import-names).
(defun fty-base (id cx)
  (let ((b (typ-base id cx)))
    (if (or (member-equal b (cx-get :fty-import-names cx))
            (prefix-of-any-kept b *fty-kept-names*))
        (concatenate 'string b "^R")
      b)))

; A generated recognizer of today's output, to run for witnesses.
(defun wit-sym (name cx) (intern$ name (cx-get :witness-pkg cx)))

; --- Candidate values, for witnesses -------------------------------------

(defun take-n (n l) (if (or (zp n) (endp l)) nil (cons (car l) (take-n (1- n) (cdr l)))))

(defun singletons (l) (if (endp l) nil (cons (list (car l)) (singletons (cdr l)))))

(defun cons-each (x ls) (if (endp ls) nil (cons (cons x (car ls)) (cons-each x (cdr ls)))))

; All tuples with one element from each list, the first CAP of them,
; varying the last position fastest.
(defun product1 (xs rest cap)
  (if (or (endp xs) (zp cap)) nil
    (let ((here (take-n cap (cons-each (car xs) rest))))
      (append here (product1 (cdr xs) rest (- cap (len here)))))))

(defun product (lists cap)
  (if (endp lists) (list nil)
    (product1 (car lists) (product (cdr lists) cap) cap)))

(defun struct-value (fs vals)
  (if (endp fs) nil
    (cons (cons (tag-kw (second (car fs))) (car vals)) (struct-value (cdr fs) (cdr vals)))))

(defun cands-struct (fs tuples)
  (if (endp tuples) nil
    (cons (cons :%rec (struct-value fs (car tuples))) (cands-struct fs (cdr tuples)))))

;  Candidates per type: products are cut at *PRODUCT-CAP* before a type's
;  generated recognizer filters them (a type without parameters), and at
;  *CAND-CAP* after. MEMO: alist type id -> its candidates.
(defconst *cand-cap* 12)
(defconst *product-cap* 400)

(defun filter-accepted (pred vals state)
  (if (endp vals) (mv nil state)
    (mv-let (erp r state)
      (trans-eval (list pred (list 'quote (car vals))) 'il2acl2-fty state t)
      (mv-let (rest state) (filter-accepted pred (cdr vals) state)
        (mv (if (and (not erp) (cdr r)) (cons (car vals) rest) rest) state)))))

(defun typ-has-params (id cx)
  (mv-let (ps more) (def-parts (typ-form id cx))
    (declare (ignore more))
    (consp ps)))

(mutual-recursion
 (defun cands (ty d memo cx state)
   ;; (mv vals memo state)
   (cond ((atom-is ty "BOOL") (mv '(nil t) memo state))
         ((atom-is ty "NAT") (mv '(0 1 2 4 8 16 32 64) memo state))
         ((atom-is ty "INT") (mv '(0 1) memo state))
         ((atom-is ty "RAT") (mv '(0) memo state))
         ((atom-is ty "TEXT") (mv '("") memo state))
         ((is ty "VAR")
          (if (or (member-equal (second ty) (cx-get :tparams cx))
                  (null (typ-form (second ty) cx)))      ; a type parameter
              (mv '(0) memo state)
            (cands-typ (second ty) d memo cx state)))
         ((is ty "TUP")
          (mv-let (ls memo state) (cands-binds (cdr ty) d memo cx state)
            (mv (product ls *product-cap*) memo state)))
         ((nodep ty "ITER" 2)
          (if (zp d) (mv (list nil) memo state)
            (mv-let (ec memo state) (cands (second ty) (1- d) memo cx state)
              (let ((ec (take-n 3 ec)) (it (third ty)))
                (mv (cond ((atom-is it "LIST1") (singletons ec))
                          ((atom-is it "OPT") (cons nil (singletons ec)))
                          ((atom-is it "LIST")    ; lengths a premise may ask for (16 lanes)
                           (append (cons nil (singletons ec))
                                   (and (consp ec)
                                        (list (make-list 2 :initial-element (car ec))
                                              (make-list 4 :initial-element (car ec))
                                              (make-list 8 :initial-element (car ec))
                                              (make-list 16 :initial-element (car ec))))))
                          (t (list nil)))
                    memo state)))))
         (t (mv nil memo state))))
 (defun cands-binds (bs d memo cx state)
   (if (endp bs) (mv nil memo state)
     (mv-let (v memo state) (cands (third (car bs)) d memo cx state)
       (mv-let (rest memo state) (cands-binds (cdr bs) d memo cx state)
         (mv (cons v rest) memo state)))))
 (defun cands-typ (id d memo cx state)
   (let ((hit (assoc-equal id memo)))
     (cond (hit (mv (cdr hit) memo state))
           ((zp d) (mv nil memo state))
           (t (mv-let (vs memo state) (cands-insts (cddr (typ-form id cx)) (1- d) memo cx state)
                (mv-let (vs state)
                  (if (typ-has-params id cx) (mv vs state)
                    (filter-accepted (wit-sym (tbl-name :typ id cx) cx) vs state))
                  (let ((vs (take-n *cand-cap* vs)))
                    (mv vs (acons id vs memo) state))))))))
 (defun cands-insts (xs d memo cx state)
   (cond ((endp xs) (mv nil memo state))
         ((is (car xs) "INST")
          (mv-let (v memo state) (cands-deftyp (car (last (car xs))) d memo cx state)
            (mv-let (rest memo state) (cands-insts (cdr xs) d memo cx state)
              (mv (append v rest) memo state))))
         (t (cands-insts (cdr xs) d memo cx state))))
 (defun cands-deftyp (dt d memo cx state)
   (cond ((nodep dt "ALIAS" 1) (cands (second dt) (1+ d) memo cx state)) ; an alias costs no depth
         ((is dt "STRUCT")
          (mv-let (ls memo state) (cands-fields (cdr dt) d memo cx state)
            (mv (cands-struct (cdr dt) (product ls *product-cap*)) memo state)))
         ((is dt "VARIANT") (cands-cases (cdr dt) d memo cx state))
         (t (mv nil memo state))))
 (defun cands-fields (fs d memo cx state)
   (if (endp fs) (mv nil memo state)
     (mv-let (v memo state) (cands (third (car fs)) d memo cx state)
       (mv-let (rest memo state) (cands-fields (cdr fs) d memo cx state)
         (mv (cons v rest) memo state)))))
 (defun cands-cases (cs d memo cx state)
   (if (endp cs) (mv nil memo state)
     (let* ((c (car cs)) (m (second c)) (ty (third c)))
       (mv-let (comps memo state)
         (if (is ty "TUP")
             (mv-let (ls memo state) (cands-binds (cdr ty) d memo cx state)
               (mv (product ls *product-cap*) memo state))
           (mv-let (vs memo state) (cands ty d memo cx state)
             (mv (singletons vs) memo state)))
         (mv-let (rest memo state) (cands-cases (cdr cs) d memo cx state)
           (mv (append (cond ((not (atom-free-p m)) (cons-each (tag-kw m) comps))
                             ;; an elided newtype is its one component; several
                             ;; components are the bare list
                             ((and (is ty "TUP") (consp (cdr ty)) (consp (cddr ty))) comps)
                             (t (strip-cars comps)))
                       rest)
               memo state)))))))

; The first candidate the generated predicate accepts: (mv found value state).
(defun first-accepted (pred args vals state)
  (if (endp vals) (mv nil nil state)
    (mv-let (erp r state)
      (trans-eval (list* pred (list 'quote (car vals)) args) 'il2acl2-fty state t)
      (if (and (not erp) (cdr r))
          (mv t (car vals) state)
        (first-accepted pred args (cdr vals) state)))))

; --- Field types ---------------------------------------------------------
;
; cx :fty-defined lists the type ids that have a fixtype so far.

(defun var-noargs-p (ty cx)
  (and (is ty "VAR") (true-listp ty) (= (len ty) 2) (stringp (second ty))
       (not (member-equal (second ty) (cx-get :tparams cx)))))

(defun fty-known (id grp cx)
  (or (member-equal id grp) (member-equal id (cx-get :fty-defined cx))))

; The FTY type of a field: (:typ id) (:list id) (:opt id) (:list-opt id),
; or nil for a field left untyped and checked by :REQUIRE.
(defun fmap (ty grp cx)
  (cond ((var-noargs-p ty cx)
         (and (fty-known (second ty) grp cx) (list :typ (second ty))))
        ((and (nodep ty "ITER" 2) (var-noargs-p (second ty) cx)
              (fty-known (second (second ty)) grp cx))
         (cond ((atom-is (third ty) "LIST") (list :list (second (second ty))))
               ((and (atom-is (third ty) "OPT") (not (member-equal (second (second ty)) grp)))
                (list :opt (second (second ty))))
               (t nil)))
        ((and (nodep ty "ITER" 2) (atom-is (third ty) "OPT")
              (nodep (second ty) "ITER" 2) (atom-is (third (second ty)) "LIST")
              (var-noargs-p (second (second ty)) cx)
              (not (member-equal (second (second (second ty))) grp))
              (fty-known (second (second (second ty))) grp cx))
         (list :list-opt (second (second (second ty)))))
        (t nil)))

(defun spec-name (spec cx)
  (let ((b (fty-base (second spec) cx)))
    (case (car spec)
      (:typ b)
      (:list (concatenate 'string b "-LIST"))
      (:opt (concatenate 'string b "-OPT"))
      (t (concatenate 'string b "-LIST-OPT")))))

; --- Field names: the spec's variables ------------------------------------
;
; cx :fty-vars: alist type id -> the spec's first variable for it
; (il/wasm-<v>.vars.lsp). A field whose IL name is "_" or spells its type
; (labelidx*) is named by the type with each type id replaced by its
; variable (l*); list(X) counts as X*. A type without a variable takes that
; of the type it is an alias of (funcidx: x of idx). A variable that mangles
; to a reserved name (t for valtype) gives way to the type id.

(defun iter-mark (it)
  (cond ((atom-is it "OPT") "?") ((atom-is it "LIST1") "+") (t "*")))

(defun list-param (ty)
  ;; X of list(X): (var "list" (typ X)), else nil
  (and (is ty "VAR") (equal (second ty) "list") (consp (cddr ty))
       (is (third ty) "TYP") (second (third ty))))

(defun type-spelling (ty vars)
  ;; the spec's spelling of a field type; VARS nil: the type ids themselves
  (cond ((list-param ty) (concatenate 'string (type-spelling (list-param ty) vars) "*"))
        ((and (is ty "VAR") (stringp (second ty)))
         (or (cdr (assoc-equal (second ty) vars)) (second ty)))
        ((nodep ty "ITER" 2) (concatenate 'string (type-spelling (second ty) vars) (iter-mark (third ty))))
        ((and (symbolp ty) ty) (string-downcase (symbol-name ty)))
        (t "field")))

(defun field-base (ilname ty cx)
  (let ((plain (type-spelling ty nil)))
    (if (or (equal ilname "_") (equal ilname plain))
        (let ((v (base-name (type-spelling ty (cx-get :fty-vars cx)) nil)))
          (if (member-equal v *reserved-var-names*) (base-name plain nil) v))
      (base-name ilname nil))))

; Field names, unique within the case: (name-string ...).
(defun uniq-name (s used n)
  (let ((c (if (= n 1) s (concatenate 'string s "-" (nat-str n)))))
    (if (member-equal c used) (uniq-name s used (1+ n)) c)))

; --- One case ----------------------------------------------------------
;
; A field: (sym spec ilname ty), sym the field's variable (a translator
; variable symbol, so that the compiled :REQUIRE refers to it).

(defun case-binds (c)
  (let ((ty (third c)))
    (if (and (is ty "TUP") (true-listp ty)) (cdr ty) (list (list 'bind "_" ty)))))

; A field name that is a name users need unqualified (LIST, NULL, ...)
; gets ^R; other Common Lisp names become the FTY package's own symbols.
(defun kept-field-name (s)
  (if (member-equal s *fty-kept-names*) (concatenate 'string s "^R") s))

(defun case-fields (bs grp used cx)
  (if (endp bs) nil
    (let* ((name (second (car bs))) (ty (third (car bs)))
           (u (uniq-name (kept-field-name (field-base name ty cx)) used 1)))
      (cons (list (gsym u) (fmap ty grp cx) name ty)
            (case-fields (cdr bs) grp (cons u used) cx)))))

(defun fields-env (fs env)
  (if (endp fs) env
    (fields-env (cdr fs) (if (equal (third (car fs)) "_") env
                           (acons (third (car fs)) (first (car fs)) env)))))

; Tests for the untyped fields.
(defun dep-tests (fs env cx)
  (cond ((endp fs) (mv nil cx))
        ((second (car fs)) (dep-tests (cdr fs) env cx))
        (t (mv-let (c cx) (crec (fourth (car fs)) (first (car fs)) env cx)
             (mv-let (rest cx) (dep-tests (cdr fs) env cx)
               (mv (cons (list :test c) rest) cx))))))

; (mv require cx): the term, or t.
(defun case-require (c fs cx)
  (let ((env (fields-env fs nil)))
    (mv-let (tests cx) (dep-tests fs env cx)
      (mv-let (psteps env2 cx) (cprems (case-prems c) env cx)
        (declare (ignore env2))
        (mv (build-steps (append tests psteps) t) cx)))))

(defun field-cands (fs cx state)
  ;; candidate values per field; a field of a named type keeps only values
  ;; its generated recognizer accepts
  (if (endp fs) (mv nil state)
    (mv-let (vs memo state) (cands (fourth (car fs)) 4 nil cx state)
      (declare (ignore memo))
      (mv-let (rest state) (field-cands (cdr fs) cx state)
        (mv (cons vs rest) state)))))

;  FTY verifies the guards of the functions it defines, and some generated
;  recognizers are not guard-verified: every call to a function other than a
;  primitive with guard T goes through EC-CALL (logically the identity).
;  Arithmetic macros become their functions first (EC-CALL takes a function).
(defun binary-chain (fn args)
  (if (endp (cdr args)) (car args) (list fn (car args) (binary-chain fn (cdr args)))))

(defun unmacro (x)
  ;; one level: (* a b c) -> (binary-* a (binary-* b c)), (<= a b) -> (not (< b a)), ...
  (case (car x)
    (* (binary-chain 'binary-* (cdr x)))
    (+ (binary-chain 'binary-+ (cdr x)))
    (- (if (endp (cddr x)) (list 'unary-- (cadr x))
         (list 'binary-+ (cadr x) (list 'unary-- (caddr x)))))
    (<= (list 'not (list '< (caddr x) (cadr x))))
    (> (list '< (caddr x) (cadr x)))
    (>= (list 'not (list '< (cadr x) (caddr x))))
    (1+ (list 'binary-+ 1 (cadr x)))
    (1- (list 'binary-+ -1 (cadr x)))
    (t x)))

(defconst *guard-t-heads*
  '(and or not if list list* cons equal null consp atom natp integerp rationalp
    booleanp stringp symbolp eq eql))

(mutual-recursion
 (defun gsafe (x wrld)
   ;; (mv term macros-left)
   (cond ((or (atom x) (gsym-p x) (fsym-p x)) (mv x nil))     ; a variable
         ((member-eq (car x) '(quote declare)) (mv x nil))
         ((not (equal (unmacro x) x)) (gsafe (unmacro x) wrld))
         ((member-eq (car x) *guard-t-heads*)
          (mv-let (as bad) (gsafe-list (cdr x) wrld) (mv (cons (car x) as) bad)))
         ((member-eq (car x) '(let let*))
          (mv-let (bs bad) (gsafe-binds (cadr x) wrld)
            (mv-let (body bad2) (gsafe-list (cddr x) wrld)
              (mv (list* (car x) bs body) (append bad bad2)))))
         (t (mv-let (as bad) (gsafe-list (cdr x) wrld)
              (mv (list 'ec-call (cons (car x) as))
                  (if (and (symbolp (car x)) (acl2::getpropc (car x) 'acl2::macro-body nil wrld))
                      (cons (car x) bad) bad))))))
 (defun gsafe-list (l wrld)
   (if (atom l) (mv l nil)
     (mv-let (a bad) (gsafe (car l) wrld)
       (mv-let (as bad2) (gsafe-list (cdr l) wrld)
         (mv (cons a as) (append bad bad2))))))
 (defun gsafe-binds (bs wrld)
   (if (atom bs) (mv bs nil)
     (mv-let (v bad) (gsafe (cadr (car bs)) wrld)
       (mv-let (rest bad2) (gsafe-binds (cdr bs) wrld)
         (mv (cons (list (car (car bs)) v) rest) (append bad bad2)))))))

;  (AND a ... T) without the T (FTY makes a rewrite rule per conjunct).
(mutual-recursion
 (defun drop-true (x)
  (cond ((and (consp x) (eq (car x) 'and))
         (let ((as (remove-equal t (cdr x))))
           (cond ((endp as) t) ((endp (cdr as)) (drop-true (car as)))
                 (t (cons 'and (drop-true-list as))))))
        (t x)))
 (defun drop-true-list (l) (if (endp l) nil (cons (drop-true (car l)) (drop-true-list (cdr l))))))

(defun fty-field (f req wit cx)
  ;; (sym [type] [:reqfix (if req sym 'w)])
  (let* ((sym (first f)) (spec (second f))
         (ty (and spec (list (fsym (spec-name spec cx))))))
    (append (list sym) ty
            (and (not (equal req t))
                 (list :reqfix (list 'if req sym (list 'quote wit)))))))

(defun fty-fields (fs req wit cx)
  (if (endp fs) nil
    (cons (fty-field (car fs) req (car wit) cx) (fty-fields (cdr fs) req (cdr wit) cx))))

; (mv product specs errs cx state) for one case of a variant.
; FORM :tagged, a value (:TAG f ...); :bare, an atom-free case, the list (f ...).
(defun fty-case-form (c form pred grp cx state)
  (let* ((m (second c))
         (fs (case-fields (case-binds c) grp nil cx)))
    (mv-let (req cx) (case-require c fs cx)
     (mv-let (req macros) (gsafe (drop-true req) (w state))
      (if macros
          (mv nil nil (list (list :macro-in-require m macros)) cx state)
      (if (equal req t)
          (mv (list (tag-kw m) (fty-fields fs t nil cx)) (strip-cadrs-of fs) nil cx state)
        (mv-let (fcands state) (field-cands fs cx state)
          (mv-let (found wit state)
            (first-accepted pred nil (if (eq form :bare) (product fcands 5000)
                                       (cons-each (tag-kw m) (product fcands 5000)))
                            state)
            (if (not found)
                (mv nil nil (list (list :no-witness m)) cx state)
              (mv (list (tag-kw m) (fty-fields fs req (if (eq form :bare) wit (cdr wit)) cx) :require req)
                  (strip-cadrs-of fs) nil cx state))))))))))

(defun fty-cases (cs pred grp cx state)
  (if (endp cs) (mv nil nil nil cx state)
    (mv-let (p specs errs cx state) (fty-case-form (car cs) :tagged pred grp cx state)
      (mv-let (ps specs2 errs2 cx state) (fty-cases (cdr cs) pred grp cx state)
        (mv (if p (cons p ps) ps) (append specs specs2) (append errs errs2) cx state)))))

; --- Fixtypes: leaves, lists, options --------------------------------------

(defun fixtype-events (name pred wit)
  ;; NAME-FIX, its two theorems and DEFFIXTYPE NAME
  (let ((fix (fs name "-FIX"))
        (x (fsym "X")))
    (list (list 'defun fix (list x) (list 'declare (list 'xargs :guard t))
                (list 'if (list pred x) x (list 'quote wit)))
          (list 'defthm (fs name "-P-OF-" name "-FIX")
                (list pred (list fix x)))
          (list 'defthm (fs name "-FIX-WHEN-" name "-P")
                (list 'implies (list pred x) (list 'equal (list fix x) x)))
          (list (ftysym "DEFFIXTYPE") (fsym name) :pred pred :fix fix
                :equiv (fs name "-EQUIV") :define t))))

;  The basic fact of a leaf: the ACL2 type its values have (natp for uN,
;  true-listp for name, ...), from its definition; nil when none is known.
(mutual-recursion
 (defun ty-fact (ty d cx)
   (cond ((zp d) nil)
         ((atom-is ty "NAT") 'natp)
         ((atom-is ty "INT") 'integerp)
         ((atom-is ty "TEXT") 'stringp)
         ((atom-is ty "BOOL") 'booleanp)
         ((nodep ty "ITER" 2) 'true-listp)            ; X*, X+, X? (nil or (v))
         ((and (is ty "VAR") (stringp (second ty)) (typ-form (second ty) cx))
          (typ-fact (second ty) (1- d) cx))
         (t nil)))
 (defun deftyp-fact (dt d cx)
   (cond ((nodep dt "ALIAS" 1) (ty-fact (second dt) d cx))
         ((is dt "STRUCT") 'consp)
         ((and (is dt "VARIANT") (consp (cdr dt)) (not (atom-free-p (second (cadr dt))))) 'consp)
         ((and (is dt "VARIANT") (consp (cdr dt)) (null (cddr dt)))     ; one atom-free case
          (let ((bs (case-binds (cadr dt))))
            (if (and (consp bs) (null (cdr bs))) (ty-fact (third (car bs)) d cx) 'true-listp)))
         (t nil)))
 (defun insts-facts (xs d cx)
   (cond ((endp xs) nil)
         ((is (car xs) "INST") (cons (deftyp-fact (car (last (car xs))) d cx) (insts-facts (cdr xs) d cx)))
         (t (insts-facts (cdr xs) d cx))))
 (defun typ-fact (id d cx)
   ;; the fact of every instance, if they agree
   (let ((fs (insts-facts (cddr (typ-form id cx)) d cx)))
     (and (consp fs) (car fs) (equal (remove-duplicates-equal fs) (list (car fs))) (car fs)))))

(defun leaf-events (id wit cx)
  ;; NAME-P: the generated recognizer with guard T (disabled), its fixtype and
  ;; its basic fact
  (let* ((name (fty-base id cx)) (x (fsym "X")) (pred (fs name "-P"))
         (fact (typ-fact id 8 cx)))
    (append (list (list 'defun pred (list x)
                        (list 'declare (list 'xargs :guard t))
                        (list 'ec-call (list (gsym (tbl-name :typ id cx)) x)))
                  (list 'in-theory (list 'disable pred)))
            (fixtype-events name pred wit)
            (and fact
                 (list (list 'defthm (fs (symbol-name fact) "-WHEN-" name "-P")
                             (list 'implies (list pred x) (list fact x))
                             :hints (list (list "Goal" :in-theory (list 'enable pred)))
                             :rule-classes :compound-recognizer))))))

; (mv events errs state)
(defun leaves-events (ids cx state)
  (if (endp ids) (mv nil nil state)
    (mv-let (vs memo state) (cands-typ (car ids) 5 nil cx state)
      (declare (ignore memo))
      (mv-let (found wit state)
        (first-accepted (wit-sym (tbl-name :typ (car ids) cx) cx) nil vs state)
        (mv-let (evs errs state) (leaves-events (cdr ids) cx state)
          (if found
              (mv (append (leaf-events (car ids) wit cx) evs) errs state)
            (mv evs (cons (list :no-leaf-witness (car ids)) errs) state)))))))

(defun list-event (spec cx)
  (list (ftysym "DEFLIST") (fsym (spec-name spec cx))
        :elt-type (fsym (fty-base (second spec) cx)) :true-listp t))

(defun opt-events (spec cx)
  ;; an option x? is nil or (v)
  (let* ((name (spec-name spec cx))
         (elt (fs (fty-base (second spec) cx) (if (eq (car spec) :opt) "-P" "-LIST-P")))
         (pred (fs name "-P"))
         (x (fsym "X")))
    (cons (list 'defun pred (list x) (list 'declare (list 'xargs :guard t))
                (list 'or (list 'null x)
                      (list 'and (list 'consp x) (list 'null (list 'cdr x))
                            (list elt (list 'car x)))))
          (fixtype-events name pred nil))))

;  The lists and options SPECS need that are not defined yet (cx :fty-made,
;  spec names), each once; a list of options needs the list first.
;  (mv events cx)
(defun need-specs (specs grp cx)
  (if (endp specs) (mv nil cx)
    (let* ((s (car specs)))
      (if (or (null s) (eq (car s) :typ) (member-equal (second s) grp)
              (member-equal (spec-name s cx) (cx-get :fty-made cx)))
          (need-specs (cdr specs) grp cx)
        (mv-let (pre cx)
          (if (eq (car s) :list-opt) (need-specs (list (list :list (second s))) grp cx) (mv nil cx))
          (let ((cx (cx-put :fty-made (cons (spec-name s cx) (cx-get :fty-made cx)) cx)))
            (mv-let (rest cx) (need-specs (cdr specs) grp cx)
              (mv (append pre
                          (if (eq (car s) :list) (list (list-event s cx)) (opt-events s cx))
                          rest)
                  cx))))))))

; --- Records: (:%REC (:F1 . v1) ... (:Fn . vn)), fields in order -------

(defun remove-if-not-inst (xs)
  (cond ((endp xs) nil)
        ((is (car xs) "INST") (cons (car xs) (remove-if-not-inst (cdr xs))))
        (t (remove-if-not-inst (cdr xs)))))

(defun typ-deftyp (id cx)
  ;; the deftyp of a one-instance type, or nil
  (let* ((x (typ-form id cx)) (insts (remove-if-not-inst (cddr x))))
    (and (consp insts) (null (cdr insts)) (car (last (car insts))))))

(defun cdr-n (i y) (if (zp i) y (list 'cdr (cdr-n (1- i) y))))

(defun rec-field-name (atom)
  (let ((s (string-upcase atom)))
    (if (member-equal s *reserved-var-names*) (concatenate 'string s "^R") (kept-field-name s))))

(defun rec-fields (fs grp cx)
  ;; IL (field ATOM ty) -> (sym spec "_" ty)
  (if (endp fs) nil
    (let* ((f (car fs)) (ty (third f)))
      (cons (list (gsym (rec-field-name (second f))) (fmap ty grp cx) "_" ty)
            (rec-fields (cdr fs) grp cx)))))

(defun rec-shape (ilfs i x)
  (if (endp ilfs) nil
    (let ((cell (list 'car (cdr-n i x))))
      (list* (list 'consp cell) (list 'eq (list 'car cell) (tag-kw (second (car ilfs))))
             (rec-shape (cdr ilfs) (1+ i) x)))))

(defun rec-flex-fields (fs i cx)
  (if (endp fs) nil
    (cons (append (list (first (car fs)))
                  (and (second (car fs)) (list :type (fsym (spec-name (second (car fs)) cx))))
                  (list :acc-body (list 'cdr (list 'car (cdr-n i (xvar))))))
          (rec-flex-fields (cdr fs) (1+ i) cx))))

(defun with-reqfix (flexfs fs req wit)
  ;; add :reqfix to each flex field
  (if (endp flexfs) nil
    (cons (append (car flexfs) (list :reqfix (list 'if req (first (car fs)) (list 'quote (car wit)))))
          (with-reqfix (cdr flexfs) (cdr fs) req (cdr wit)))))

(defun rec-ctor (ilfs fs)
  (if (endp ilfs) nil
    (cons (list 'cons (tag-kw (second (car ilfs))) (first (car fs)))
          (rec-ctor (cdr ilfs) (cdr fs)))))

; (mv event specs errs cx state): a record type as a one-product defflexsum.
(defun fty-rec (id ilfs pred grp cx state)
  (let* ((fs (rec-fields ilfs grp cx))
         (x (xvar)) (name (fty-base id cx)))
    (mv-let (tests cx) (dep-tests fs nil cx)
      (mv-let (req macros) (gsafe (drop-true (build-steps tests t)) (w state))
        (if macros (mv nil nil (list (list :macro-in-require id macros)) cx state)
          (mv-let (wit-ok wit state)
            (if (equal req t) (mv t nil state)
              (mv-let (fcands state) (field-cands fs cx state)
                (first-accepted pred nil (cands-struct ilfs (product fcands 5000)) state)))
            (if (not wit-ok) (mv nil nil (list (list :no-witness id)) cx state)
              (let* ((flexfs (rec-flex-fields fs 1 cx))
                     (flexfs (if (equal req t) flexfs
                               (with-reqfix flexfs fs req (strip-cdrs (cdr wit))))))
                (mv (list (ftysym "DEFFLEXSUM") (fsym name) :xvar (xvar)
                          (append (list (intern$ name "KEYWORD")
                                        :shape (list* 'and (list 'consp x) (list 'eq (list 'car x) :%rec)
                                                      (list 'true-listp (list 'cdr x))
                                                      (list 'eql (list 'len (list 'cdr x)) (len ilfs))
                                                      (rec-shape ilfs 1 x))
                                        :fields flexfs
                                        :ctor-body (list* 'list :%rec (rec-ctor ilfs fs))
                                        :type-name (fsym name))
                                  (and (not (equal req t)) (list :require req))))
                    (strip-cadrs-of fs) nil cx state)))))))))

; --- Classification ----------------------------------------------------
;
; :sum (tagged variant), :prod (one atom-free case of several fields), :rec,
; :alias (of a type with an FTY type of its own), :leaf, :params (none).

(defun real-fty-p (id cx) (member-equal id (cx-get :fty-real cx)))

(defun typ-kind (id cx)
  (if (typ-has-params id cx) :params
    (let ((dt (typ-deftyp id cx)))
      (cond ((is dt "STRUCT") :rec)
            ((and (is dt "VARIANT") (consp (cdr dt)) (not (atom-free-p (second (cadr dt))))) :sum)
            ((and (is dt "VARIANT") (consp (cdr dt)) (null (cddr dt))
                  (<= 2 (len (case-binds (cadr dt)))))
             :prod)
            ((and (nodep dt "ALIAS" 1) (var-noargs-p (second dt) cx)
                  (real-fty-p (second (second dt)) cx))
             :alias)
            (t :leaf)))))

(defun ids-of-kinds (ids kinds cx)
  (cond ((endp ids) nil)
        ((member-eq (typ-kind (car ids) cx) kinds) (cons (car ids) (ids-of-kinds (cdr ids) kinds cx)))
        (t (ids-of-kinds (cdr ids) kinds cx))))

; (mv events specs errs cx state) for the FTY members GRP of a unit.
(defun fty-group-1 (ids grp cx state)
  (if (endp ids) (mv nil nil nil cx state)
    (let* ((id (car ids))
           (pred (wit-sym (tbl-name :typ id cx) cx))
           (dt (typ-deftyp id cx)))
      (mv-let (ev specs errs cx state)
        (case (typ-kind id cx)
          (:rec (fty-rec id (cdr dt) pred grp cx state))
          (:prod (mv-let (p specs errs cx state) (fty-case-form (cadr dt) :bare pred grp cx state)
                   (mv (and p (list* (ftysym "DEFPROD") (fsym (fty-base id cx)) (second p)
                                     :layout :list :xvar (xvar) (cddr p)))
                       specs errs cx state)))
          (otherwise
           (mv-let (ps specs errs cx state) (fty-cases (cdr dt) pred grp cx state)
             (mv (list* (ftysym "DEFTAGSUM") (fsym (fty-base id cx)) :layout :list :xvar (xvar) ps)
                 specs errs cx state))))
        (mv-let (sums specs2 errs2 cx state) (fty-group-1 (cdr ids) grp cx state)
          (mv (if ev (cons ev sums) sums)
              (append specs specs2) (append errs errs2) cx state))))))

(defun group-lists (specs grp cx)
  ;; the lists of group members the cases use, once each
  (cond ((endp specs) nil)
        ((and (consp (car specs)) (eq (car (car specs)) :list) (member-equal (second (car specs)) grp))
         (cons (list-event (car specs) cx)
               (group-lists (remove-equal (car specs) (cdr specs)) grp cx)))
        (t (group-lists (cdr specs) grp cx))))

; --- Ordering: deftypes only for a cycle --------------------------------
;
; With list(X) untyped (its recognizer ignores X), a recursive group of the
; IL may have no cycle among its FTY types. Then each type is its own event,
; in an order where a type comes after the types its fields name.

(defun ev-name (ev) (cdr (second ev)))          ; the fsym's string

(defun fsyms-in (x acc)
  ;; the FTY names X mentions, except a product's own :TYPE-NAME
  (cond ((fsym-p x) (if (member-equal (cdr x) acc) acc (cons (cdr x) acc)))
        ((and (consp x) (eq (car x) :type-name) (consp (cdr x))) (fsyms-in (cddr x) acc))
        ((consp x) (fsyms-in (cdr x) (fsyms-in (car x) acc)))
        (t acc)))

(defun ev-deps (ev names)
  ;; the group events this event's fields name; a type naming itself is
  ;; never ready, so it lands in deftypes
  (intersection-equal (fsyms-in (cddr ev) nil) names))

(defun ready-evs (evs done names)
  (cond ((endp evs) nil)
        ((subsetp-equal (ev-deps (car evs) names) done) (car evs))
        (t (ready-evs (cdr evs) done names))))

(defun topo-evs (evs done names n)
  ;; (mv ordered ok): ok nil when a cycle remains
  (cond ((endp evs) (mv nil t))
        ((zp n) (mv nil nil))
        (t (let ((ev (ready-evs evs done names)))
             (if (null ev) (mv nil nil)
               (mv-let (rest ok) (topo-evs (remove-equal ev evs) (cons (ev-name ev) done) names (1- n))
                 (mv (cons ev rest) ok)))))))

;; --- Split: a variant's cases in the spec's families (T1 option 2) --------
;;
;; FTY's deftranssum refuses recursive members, so the join is a defflexsum.
;; The recursive cases stay direct products of the sum. The others, in IL
;; order, go into families: each a deftagsum defined before the group, joined
;; as a product whose value is the family's own value (same data). Lemmas
;; tell FTY which tags each family has. NAME-FLAT-KIND is the case's kind
;; whatever its family.

(defun concat-all (ls) (if (endp ls) nil (append (car ls) (concat-all (cdr ls)))))

(defun dup-names (l)
  (cond ((endp l) nil)
        ((member-equal (car l) (cdr l)) (cons (car l) (dup-names (cdr l))))
        (t (dup-names (cdr l)))))

(defun prod-types (fields)
  (if (endp fields) nil
    (let ((f (car fields)))
      (if (and (consp (cdr f)) (fsym-p (second f)))
          (cons (cdr (second f)) (prod-types (cdr fields)))
        (prod-types (cdr fields))))))

(defun prod-recursive-p (p rec-names)
  (intersectp-equal (prod-types (second p)) rec-names))

(defun split-prods (ps rec-names)
  ;; (mv recursive others)
  (if (endp ps) (mv nil nil)
    (mv-let (r o) (split-prods (cdr ps) rec-names)
      (if (prod-recursive-p (car ps) rec-names)
          (mv (cons (car ps) r) o)
        (mv r (cons (car ps) o))))))

(defun family-fn-cases (chunks j)
  (if (endp chunks) (list (list 'otherwise 0))
    (cons (list (strip-cars (car chunks)) j) (family-fn-cases (cdr chunks) (1+ j)))))

(defun family-fn-events (sum chunks)
  ;; SUM-FAMILY: a tag's family number (0: none), disabled, so that a
  ;; family's :cond rewrites to a constant instead of splitting on its tags
  (let ((k (fsym "K")) (f (fs sum "-FAMILY")))
    (list (list 'defun f (list k) (list 'declare (list 'xargs :guard t))
                (list* 'case k (family-fn-cases chunks 1)))
          (list 'in-theory (list 'disable f)))))

(defun family-lemmas (sum fam j tags)
  ;; what FTY's kind proofs need about family FAM, number J, with TAGS
  (let* ((x (fsym "X")) (k (fsym "K")) (f (fs sum "-FAMILY"))
         (pred (fs fam "-P")) (fix (fs fam "-FIX")))
    (list
     (list 'defthm (fs fam "-FAMILY-WHEN-" fam "-P")
           (list 'implies (list pred x) (list 'equal (list f (list 'car x)) j))
           :hints (list (list "Goal" :in-theory (list 'enable pred f))))
     (list 'defthm (fs fam "-FAMILY-OF-" fam "-FIX")
           (list 'equal (list f (list 'car (list fix x))) j))
     (list 'defthm (fs "CAR-WHEN-" fam "-P-NOT-OTHER-TAG")
           (list 'implies (list 'and (list pred x) (list 'syntaxp (list 'quotep k))
                                (list 'not (list 'member-equal k (list 'quote tags))))
                 (list 'not (list 'equal (list 'car x) k)))
           :hints (list (list "Goal" :in-theory (list 'enable pred)))))))

(defun field-flex (f i)
  ;; (sym [:type T] :acc-body (car (cdr ... x)) [:reqfix r]); car/cdr so that
  ;; the fix function's measure proof needs no lemma about nth
  (let* ((sym (first f)) (rest (cdr f))
         (ty (and (consp rest) (fsym-p (car rest)) (list :type (car rest))))
         (rest (if ty (cdr rest) rest)))
    (append (list sym) ty (list :acc-body (list 'car (cdr-n i (xvar)))) rest)))

(defun fields-flex (fs i)
  (if (endp fs) nil (cons (field-flex (car fs) i) (fields-flex (cdr fs) (1+ i)))))

(defun direct-prod (p sum)
  ;; a deftagsum :layout :list product, as a defflexsum product
  (let* ((tag (first p)) (fields (second p)) (x (xvar)))
    (append (list tag
                  :cond (list 'and (list 'consp x) (list 'eq (list 'car x) tag))
                  :shape (list 'and (list 'true-listp (list 'cdr x))
                               (list 'eql (list 'len (list 'cdr x)) (len fields)))
                  :fields (fields-flex fields 1)
                  :ctor-body (cons 'list (cons tag (strip-cars fields)))
                  :type-name (fs sum "-" (symbol-name tag)))
            (cddr p))))

(defun direct-prods (ps sum)
  (if (endp ps) nil (cons (direct-prod (car ps) sum) (direct-prods (cdr ps) sum))))

(defun family-prod (sum fam kind j lastp)
  (let ((x (xvar)) (v (fsym "VAL")))
    (append (list (intern$ kind "KEYWORD"))
            (and (not lastp)
                 (list :cond (list 'and (list 'consp x)
                                   (list 'equal (list (fs sum "-FAMILY") (list 'car x)) j))))
            (list :fields (list (list v :type (fsym fam) :acc-body x))
                  :ctor-body v
                  :type-name (fs fam "-WRAP")))))

(defun named-prods (ps sum)
  ;; keep the one-sum version's names: SUM-TAG, SUM-TAG->FIELD
  (if (endp ps) nil
    (cons (append (car ps) (list :base-name (fs sum "-" (symbol-name (car (car ps))))))
          (named-prods (cdr ps) sum))))

(defun families-events (sum fams chunks j)
  (if (endp fams) nil
    (let ((tags (strip-cars (car chunks))))
      (append (list (list* (ftysym "DEFTAGSUM") (fsym (car fams)) :layout :list :xvar (xvar)
                           (named-prods (car chunks) sum)))
              (family-lemmas sum (car fams) j tags)
              (families-events sum (cdr fams) (cdr chunks) (1+ j))))))

(defun family-prods (sum fams kinds j)
  (if (endp fams) nil
    (cons (family-prod sum (car fams) (car kinds) j (endp (cdr fams)))
          (family-prods sum (cdr fams) (cdr kinds) (1+ j)))))

(defun prods-with-tags (tags ps)
  ;; the products of PS whose tag is named in TAGS, in the order of PS
  (cond ((endp ps) nil)
        ((member-equal (symbol-name (car (car ps))) tags)
         (cons (car ps) (prods-with-tags tags (cdr ps))))
        (t (prods-with-tags tags (cdr ps)))))

(defun named-chunks (spec ps)
  (if (endp spec) nil
    (cons (prods-with-tags (cdr (car spec)) ps) (named-chunks (cdr spec) ps))))

(defun prefix-names (pre names)
  (if (endp names) nil
    (cons (concatenate 'string pre (car names)) (prefix-names pre (cdr names)))))

(defun member-lemmas (sum fams)
  (if (endp fams) nil
    (let ((x (fsym "X")))
      (cons (list 'defthm (fs sum "-P-WHEN-" (car fams) "-P")
                  (list 'implies (list (fs (car fams) "-P") x) (list (fs sum "-P") x))
                  :hints (list (list "Goal" :expand (list (list (fs sum "-P") x)))))
            (member-lemmas sum (cdr fams))))))

(defun user-lemmas (sum fams kinds)
  ;; for users: a family's value has the family's kind, and is its own wrap
  (if (endp fams) nil
    (let* ((x (fsym "X")) (fam (car fams)) (pred (fs fam "-P"))
           (kw (intern$ (car kinds) "KEYWORD")))
      (append
       (list (list 'defthm (fs sum "-KIND-WHEN-" fam "-P")
                   (list 'implies (list pred x) (list 'equal (list (fs sum "-KIND") x) kw))
                   :hints (list (list "Goal" :in-theory (list 'enable (fs sum "-KIND")))))
             (list 'defthm (fs fam "-WRAP->VAL-WHEN-" fam "-P")
                   (list 'implies (list pred x) (list 'equal (list (fs fam "-WRAP->VAL") x) x))
                   :hints (list (list "Goal" :in-theory (list 'enable (fs fam "-WRAP->VAL"))))))
       (user-lemmas sum (cdr fams) (cdr kinds))))))

(defun flat-kind-arms (fams kinds)
  (if (endp fams) nil
    (cons (list (intern$ (car kinds) "KEYWORD")
                (list (fs (car fams) "-KIND")
                      (list (fs (car fams) "-WRAP->VAL") (fsym "X"))))
          (flat-kind-arms (cdr fams) (cdr kinds)))))

(defun flat-kind-event (sum fams kinds)
  ;; SUM-FLAT-KIND: the kind of a case (its tag), whatever its family
  (let ((x (fsym "X")))
    (list 'defun (fs sum "-FLAT-KIND") (list x)
          (list 'declare (list 'xargs :guard (list (fs sum "-P") x)))
          (list* 'case (list (fs sum "-KIND") x)
                 (append (flat-kind-arms fams kinds)
                         (list (list 'otherwise (list (fs sum "-KIND") x))))))))

(defun fty-split (dt fams-spec)
  ;; DT: (DEFTYPES name (DEFTAGSUM sum :layout :list :xvar v . ps) . lists).
  ;; FAMS-SPEC: the families as a list of (NAME tag-name ...) covering every
  ;; non-recursive case. Returns the events of the split version, or (:error x).
  (let* ((sumev (third dt)) (sum (cdr (second sumev))) (ps (nthcdr 6 sumev))
         (lists (cdddr dt))
         (rec-names (cons sum (strip-cdrs (acl2::strip-cadrs lists)))))
    (mv-let (rec others) (split-prods ps rec-names)
      (let* ((cks (named-chunks fams-spec others))
             (fams (prefix-names (concatenate 'string sum "-") (strip-cars fams-spec)))
             (kinds (strip-cars fams-spec)))
        (if (or (set-difference-equal (strip-cars others) (strip-cars (concat-all cks)))
                (dup-names (strip-cars (concat-all cks))))
            (list :error (list :families-cover (len (concat-all cks)) :of (len others)
                               :uncovered (set-difference-equal (strip-cars others) (strip-cars (concat-all cks)))
                               :in-two (dup-names (strip-cars (concat-all cks)))))
        (append (family-fn-events sum cks)
                (families-events sum fams cks 1)
                (list (list* (ftysym "DEFTYPES") (second dt)
                             (list* (ftysym "DEFFLEXSUM") (fsym sum) :xvar (xvar)
                                    :post-pred-events (member-lemmas sum fams)
                                    (append (direct-prods rec sum) (family-prods sum fams kinds 1)))
                             lists))
                (user-lemmas sum fams kinds)
                (list (flat-kind-event sum fams kinds))))))))

;; --- Families from the spec's fragments ------------------------------
;;
;; FRAGS (il/wasm-<v>.fragments.lsp, from spec-fragments.sh): (type fragment
;; file (head ...)) per syntax declaration with cases; an uppercase head is a
;; constructor (the IL mixop up to its first %), a lowercase one an included
;; type. A family table entry (NAME fragment ...) names the fragments of TYPE
;; that make family NAME.

(defun mixop-head (m)
  (let ((i (search "%" m))) (if i (subseq m 0 i) m)))

(defun frag-entry (ty frag frags)
  (cond ((endp frags) nil)
        ((and (equal (first (car frags)) ty) (equal (second (car frags)) frag)) (car frags))
        (t (frag-entry ty frag (cdr frags)))))

(mutual-recursion
 (defun expand-heads (heads frags depth)
   ;; constructor heads, with included types replaced by their own heads
   (declare (xargs :measure (nfix depth)))
   (cond ((or (endp heads) (zp depth)) nil)
         ((upper-case-p (char (car heads) 0))
          (cons (car heads) (expand-heads (cdr heads) frags depth)))
         (t (append (type-heads (car heads) frags (1- depth))
                    (expand-heads (cdr heads) frags depth)))))
 (defun type-heads (ty frags depth)
   (declare (xargs :measure (nfix depth)))
   (let ((e (frag-entry ty "" frags)))
     (and e (expand-heads (fourth e) frags depth)))))

(defun family-heads (ty fragnames frags)
  ;; (mv heads missing-fragments)
  (if (endp fragnames) (mv nil nil)
    (mv-let (hs miss) (family-heads ty (cdr fragnames) frags)
      (let ((e (frag-entry ty (car fragnames) frags)))
        (if e (mv (append (expand-heads (fourth e) frags 8) hs) miss)
          (mv hs (cons (car fragnames) miss)))))))

(defun cases-with-heads (cs heads)
  ;; the tag names of the IL cases CS whose mixop head is in HEADS
  (cond ((endp cs) nil)
        ((member-equal (mixop-head (second (car cs))) heads)
         (cons (symbol-name (tag-kw (second (car cs)))) (cases-with-heads (cdr cs) heads)))
        (t (cases-with-heads (cdr cs) heads))))

(defun resolve-families (table ty frags cs)
  ;; (mv families errs): families as (NAME tag-name ...)
  (if (endp table) (mv nil nil)
    (mv-let (fams errs) (resolve-families (cdr table) ty frags cs)
      (mv-let (heads miss) (family-heads ty (cdr (car table)) frags)
        (mv (cons (cons (car (car table)) (cases-with-heads cs heads)) fams)
            (if miss (cons (list :no-such-fragment (car (car table)) miss) errs) errs))))))

; The idiom config's (:families "type" :table ((NAME fragment ...) ...)).
(defun families-entry (id config)
  (cond ((endp config) nil)
        ((and (eq (car (car config)) :families) (equal (second (car config)) id)) (car config))
        (t (families-entry id (cdr config)))))

; --- One unit: a syntax definition, or a recursive group ------------------
;
; (mv events errs cx state). cx: :fty-defined (ids with a fixtype), :fty-real
; (ids with an FTY type of their own), :fty-made (list and option names),
; :fty-kinds (id . kind) in IL order.

(defun note-kinds (ids cx)
  (if (endp ids) cx
    (note-kinds (cdr ids) (cx-put :fty-kinds (cons (cons (car ids) (typ-kind (car ids) cx))
                                                    (cx-get :fty-kinds cx))
                                  cx))))

(defun alias-events (ids cx)
  (if (endp ids) nil
    (let* ((tgt (second (second (typ-deftyp (car ids) cx)))) (b (fty-base tgt cx)))
      (cons (list (ftysym "DEFFIXTYPE") (fsym (fty-base (car ids) cx))
                  :pred (fs b "-P") :fix (fs b "-FIX") :equiv (fs b "-EQUIV"))
            (alias-events (cdr ids) cx)))))

(defun list-names (evs)
  ;; the names of the deflists among EVS
  (cond ((endp evs) nil)
        ((eq (car (car evs)) (ftysym "DEFLIST")) (cons (ev-name (car evs)) (list-names (cdr evs))))
        (t (list-names (cdr evs)))))

(defun fty-unit (ids cx state)
  (let* ((cx (note-kinds ids cx))
         (cx (cx-put :fn (concatenate 'string (fty-base (car ids) cx) "-FTY") cx))
         (cx (cx-put :aux nil (cx-put :n 0 (cx-put :tparams nil cx))))
         (leaves (ids-of-kinds ids '(:leaf) cx))
         (grp (ids-of-kinds ids '(:sum :prod :rec) cx)))
    (mv-let (levs lerrs state) (leaves-events leaves cx state)
      (let ((cx (cx-put :fty-defined (append leaves (cx-get :fty-defined cx)) cx)))
        (mv-let (sums specs errs cx state) (fty-group-1 grp grp cx state)
          (mv-let (needed cx) (need-specs specs grp cx)
            (let* ((lists (group-lists specs grp cx))
                   (cx (cx-put :fty-made (append (list-names lists) (cx-get :fty-made cx)) cx))
                   (evs (append sums lists))
                   (fam (and (consp grp) (families-entry (car grp) (cx-get :idiom-config cx)))))
              (mv-let (gevs gerrs)
                (mv-let (ordered ok) (topo-evs evs nil (strip-cdrs (acl2::strip-cadrs evs)) (len evs))
                  (let ((dt (and (consp grp)
                                 (list* (ftysym "DEFTYPES") (fs (fty-base (car grp) cx) "-TYPES") evs))))
                    (cond (fam
                           (mv-let (fspec ferrs)
                             (resolve-families (cadr (member :table fam)) (car grp)
                                               (cx-get :fty-fragments cx) (cdr (typ-deftyp (car grp) cx)))
                             (let ((split (if ok (list :error :families-need-a-recursive-group)
                                            (fty-split dt fspec))))
                               (if (eq (car split) :error) (mv nil (append ferrs (list (cons (car grp) (cdr split)))))
                                 (mv split ferrs)))))
                          (ok (mv ordered nil))
                          (t (mv (list dt) nil)))))
                (let* ((cx (cx-put :fty-defined (append grp (cx-get :fty-defined cx)) cx))
                       (cx (cx-put :fty-real (append grp (cx-get :fty-real cx)) cx))
                       (aliases (ids-of-kinds ids '(:alias) cx))
                       (cx (cx-put :fty-defined (append aliases (cx-get :fty-defined cx)) cx))
                       (cx (cx-put :fty-real (append aliases (cx-get :fty-real cx)) cx)))
                  (mv (append levs (reverse (cx-get :aux cx)) needed gevs (alias-events aliases cx))
                      (append lerrs errs gerrs)
                      cx state))))))))))

; The units in IL order: (id ...) per syntax definition or recursive group,
; their types only.
(defun typ-ids (forms)
  (cond ((endp forms) nil)
        ((is (car forms) "TYP") (cons (second (car forms)) (typ-ids (cdr forms))))
        (t (typ-ids (cdr forms)))))

(defun typ-units (forms)
  (cond ((endp forms) nil)
        ((is (car forms) "REC")
         (let ((ids (typ-ids (cdr (car forms)))))
           (if ids (cons ids (typ-units (cdr forms))) (typ-units (cdr forms)))))
        ((is (car forms) "TYP") (cons (list (second (car forms))) (typ-units (cdr forms))))
        (t (typ-units (cdr forms)))))

(defun take-units (units n)
  ;; the units of the first N types (a group counts as its types)
  (if (or (endp units) (zp n)) nil
    (cons (car units) (take-units (cdr units) (- n (len (car units)))))))

(defun fty-units (units cx state)
  (if (endp units) (mv nil nil cx state)
    (mv-let (evs errs cx state) (fty-unit (car units) cx state)
      (mv-let (evs2 errs2 cx state) (fty-units (cdr units) cx state)
        (mv (append evs evs2) (append errs errs2) cx state)))))

; --- Symbols -----------------------------------------------------------

(defun fty-names (x fnames acc)
  ;; the names the types define (fsyms), and the translator's symbols that
  ;; are not functions of the generated code (variables, and helpers whose
  ;; names contain %): (defined . variables)
  (cond ((fsym-p x) (if (member-equal (cdr x) (car acc)) acc (cons (cons (cdr x) (car acc)) (cdr acc))))
        ((gsym-p x) (if (or (member-equal (cdr x) fnames) (member-equal (cdr x) (cdr acc))) acc
                      (cons (car acc) (cons (cdr x) (cdr acc)))))
        ((consp x) (fty-names (cdr x) fnames (fty-names (car x) fnames acc)))
        (t acc)))

(defun fty-convert (x fnames fpkg gpkg)
  (cond ((fsym-p x) (intern$ (cdr x) fpkg))
        ((gsym-p x) (intern$ (cdr x) (if (member-equal (cdr x) fnames) gpkg fpkg)))
        ((consp x) (cons (fty-convert (car x) fnames fpkg gpkg) (fty-convert (cdr x) fnames fpkg gpkg)))
        (t x)))

(defun has-prefix (p s)
  (and (<= (length p) (length s)) (equal (subseq s 0 (length p)) p)))

(defun prefix-of-any (s bases)
  ;; S is a name FTY may derive from a type name: NAME-..., MAKE-NAME, ...
  (and (consp bases)
       (or (has-prefix (concatenate 'string (car bases) "-") s)
           (has-prefix (concatenate 'string "MAKE-" (car bases)) s)
           (has-prefix (concatenate 'string "CHANGE-" (car bases)) s)
           (has-prefix (concatenate 'string "PATBIND-" (car bases)) s)
           (prefix-of-any s (cdr bases)))))

(defun excluded-imports (imports names bases)
  ;; the imports whose name the types define, or FTY may derive from a type
  ;; name, or the types use as a variable when it is a Common Lisp symbol
  ;; (not a legal variable); NAMES: (defined . variables)
  (cond ((endp imports) nil)
        ((let ((s (symbol-name (car imports))))
           (or (member-equal s (car names)) (member-equal s bases) (prefix-of-any s bases)
               (and (member-equal s (cdr names))
                    (equal (symbol-package-name (car imports)) "COMMON-LISP"))))
         (cons (car imports) (excluded-imports (cdr imports) names bases)))
        (t (excluded-imports (cdr imports) names bases))))

(defun fty-type-names (evs)
  ;; the names of the FTY types and fixtypes defined by EVS
  (cond ((atom evs) nil)
        ((and (consp (car evs))
              (member-eq (car (car evs)) (list (ftysym "DEFTAGSUM") (ftysym "DEFFLEXSUM") (ftysym "DEFPROD")
                                               (ftysym "DEFLIST") (ftysym "DEFFIXTYPE"))))
         (cons (cdr (second (car evs))) (fty-type-names (cdr evs))))
        ((and (consp (car evs)) (eq (car (car evs)) (ftysym "DEFTYPES")))
         (append (fty-type-names (cddr (car evs))) (fty-type-names (cdr evs))))
        (t (fty-type-names (cdr evs)))))

; Standard names the FTY package imports besides ACL2's exports and the
; Common Lisp symbols (as the STD package does): B* and its tools, DEFINE.
(defconst *fty-std-imports*
  '(b* ret def-b*-binder patbind define defines defret more-returns
    defrule defruled defsection __function__ list-fix list-equiv))


(defun fty-imports ()
  (union-eq *fty-std-imports*
            (union-eq *acl2-exports* *common-lisp-symbols-from-main-lisp-package*)))

; --- Phase 1 (package IL2ACL2) and phase 2 (the FTY package) --------------
;
; The target has the main run's fields (emit.lisp) and :fty-pkg (the FTY
; package), :witness-pkg (today's package, loaded), :fragments, :vars and
; :idiom-config (files), and optionally :fty-limit (the number of types in
; IL order to cover, for measuring at smaller sizes).

(defun read-list-file (file state)
  ;; (mv erp list state); FILE nil: no list
  (if (null file) (mv nil nil state)
    (mv-let (erp objs state) (read-il-file file state)
      (mv erp (car objs) state))))

(defun vars-alist (entries acc)
  ;; (var type file) -> type . var, the first variable of a type
  (cond ((endp entries) (reverse acc))
        ((assoc-equal (second (car entries)) acc) (vars-alist (cdr entries) acc))
        (t (vars-alist (cdr entries) (acons (second (car entries)) (first (car entries)) acc)))))

(defun count-kind (k kinds)
  (cond ((endp kinds) 0)
        ((eq (cdr (car kinds)) k) (1+ (count-kind k (cdr kinds))))
        (t (count-kind k (cdr kinds)))))

(defun alias-var (id vars cx n)
  ;; the variable of ID, or of the type it is an alias of (funcidx: x of idx)
  (cond ((zp n) nil)
        ((assoc-equal id vars) (cdr (assoc-equal id vars)))
        (t (let ((dt (typ-deftyp id cx)))
             (and (nodep dt "ALIAS" 1) (var-noargs-p (second dt) cx)
                  (alias-var (second (second dt)) vars cx (1- n)))))))

(defun fty-alias-vars (ids vars cx)
  (cond ((endp ids) nil)
        ((alias-var (car ids) vars cx 8)
         (acons (car ids) (alias-var (car ids) vars cx 8) (fty-alias-vars (cdr ids) vars cx)))
        (t (fty-alias-vars (cdr ids) vars cx))))

(defun fty-phase1 (target state)
  (mv-let (rt-files rt-book state) (rt-files-for (tgt :version target) state)
    (declare (ignore rt-book))
    (mv-let (erp rt-names state) (rt-defined-names rt-files nil state)
      (if erp (mv erp state)
        (mv-let (erp forms hints state) (read-il (tgt :il target) state)
          (if erp (mv erp state)
            (mv-let (erp cfg state) (read-il-file (tgt :config target) state)
              (if erp (mv erp state)
                (mv-let (erp frags state) (read-list-file (tgt :fragments target) state)
                  (if erp (mv erp state)
                    (mv-let (erp vars state) (read-list-file (tgt :vars target) state)
                      (if erp (mv erp state)
                        (mv-let (erp icfg state) (read-list-file (tgt :idiom-config target) state)
                          (if erp (mv erp state)
                            (let* ((prep (phase1-prep forms hints (car cfg) rt-names))
                                   (cx (third prep))
                                   (cx (acons :fty-import-names (symbol-name-lst (fty-imports)) cx))
                                   (cx (acons :witness-pkg (tgt :witness-pkg target)
                                              (acons :fty-fragments frags
                                                     (acons :fty-vars (vars-alist vars nil)
                                                            (acons :idiom-config icfg cx)))))
                                   (cx (cx-put :fty-vars (fty-alias-vars (strip-cars (cx-get :typ-defs cx))
                                                                     (cx-get :fty-vars cx) cx)
                                               cx))
                                   (units (typ-units (first prep)))
                                   (units (if (natp (tgt :fty-limit target))
                                              (take-units units (tgt :fty-limit target))
                                            units)))
                              (mv-let (evs errs cx state) (fty-units units cx state)
                                (let ((errs (append errs (reverse (cx-get :errs cx)))))
                                  (if errs (mv (msg "il2acl2 FTY types: ~x0" errs) state)
                                    (let* ((fnames (append (strip-cdrs (function-names (cx-get :tbl cx)))
                                                           (cx-get :rt-names cx)))
                                           (kinds (reverse (cx-get :fty-kinds cx)))
                                           (names (fty-names evs fnames (cons nil nil)))
                                           (bases (fty-type-names evs))
                                           (excl (excluded-imports (fty-imports) names bases))
                                           (lost (intersection-eq excl *fty-kept-imports*)))
                                      (if lost (mv (msg "il2acl2 FTY types take standard names: ~x0" lost) state)
                                        (let ((state (f-put-global 'il2acl2-fty
                                                                   (list :events evs :fnames fnames
                                                                         :kinds kinds :target target)
                                                                   state)))
                                          (prog2$
                                           (cw "~%il2acl2 FTY: ~x0 types: ~x1 sums, ~x2 products, ~x3 records, ~x4 aliases, ~x5 leaves, ~x6 parameterized (no FTY type); ~x7 events~%"
                                               (len kinds) (count-kind :sum kinds) (count-kind :prod kinds)
                                               (count-kind :rec kinds) (count-kind :alias kinds)
                                               (count-kind :leaf kinds) (count-kind :params kinds) (len evs))
                                           (if (natp (tgt :fty-limit target)) ; the whole's package is kept
                                               (mv nil state)
                                           (write-file
                                            (concatenate 'string (tgt :outdir target) "package-fty.lsp")
                                            (list "; GENERATED by translate/il2acl2 (il2acl2/fty.lisp) -- do not edit."
                                                  (concatenate 'string "; " (tgt :fty-pkg target)
                                                               ": the FTY types of the WASM " (tgt :version target)
                                                               " syntax (style :idiom). It imports")
                                                  "; ACL2's exports, the Common Lisp symbols and B*, DEFINE and other"
                                                  "; standard names, minus every name the types define or bind."
                                                  "(in-package \"ACL2\")")
                                            (list (list 'defpkg (tgt :fty-pkg target)
                                                        (list 'set-difference-eq
                                                              (list 'union-eq (list 'quote *fty-std-imports*)
                                                                    (list 'union-eq '*acl2-exports*
                                                                          '*common-lisp-symbols-from-main-lisp-package*))
                                                              (list 'quote (acl2::merge-sort-symbol< excl)))))
                                            state))))))))))))))))))))))))

(defun kinds-of (k kinds)
  (cond ((endp kinds) nil)
        ((eq (cdr (car kinds)) k) (cons (car (car kinds)) (kinds-of k (cdr kinds))))
        (t (kinds-of k (cdr kinds)))))

; Runs with the FTY package current.
(defun fty-phase2 (state)
  (let* ((g (@ il2acl2-fty))
         (target (cadr (member :target g)))
         (kinds (cadr (member :kinds g)))
         (evs (fty-convert (cadr (member :events g)) (cadr (member :fnames g))
                           (tgt :fty-pkg target) (tgt :pkg target))))
    (write-file (concatenate 'string (tgt :outdir target)
                             (if (natp (tgt :fty-limit target))
                                 (concatenate 'string "syntax-" (nat-str (tgt :fty-limit target)) ".lisp")
                               "syntax.lisp"))
                (append
                 (list (concatenate 'string "; GENERATED by translate/il2acl2 (il2acl2/fty.lisp) from translate/" (tgt :il target))
                       "; -- do not edit. FTY types for the syntax (plan/wasm3-translation-refactor T3 S2),"
                       (concatenate 'string "; over the same data as the generated recognizers of " (tgt :pkg target)
                                    ", which they call for leaves")
                       "; and for the fields FTY cannot type (:require)."
                       ";"
                       (concatenate 'string "; Types in IL order (" (nat-str (len kinds)) "): "
                                    (nat-str (count-kind :sum kinds)) " sums, "
                                    (nat-str (count-kind :prod kinds)) " products, "
                                    (nat-str (count-kind :rec kinds)) " records, "
                                    (nat-str (count-kind :alias kinds)) " aliases, "
                                    (nat-str (count-kind :leaf kinds)) " leaves (fixtypes around the generated"))
                 (list (concatenate 'string "; recognizer), " (nat-str (count-kind :params kinds))
                                    " parameterized (no FTY type; fields of these types are checked by :require):"))
                 (comment-lines ";   " (list (join-words (kinds-of :params kinds))))
                 (list ";" "; Leaves:")
                 (comment-lines ";   " (list (join-words (kinds-of :leaf kinds))))
                 (list ""
                       (concatenate 'string "(in-package \"" (tgt :fty-pkg target) "\")")
                       ""
                       (concatenate 'string "(include-book \"" (tgt :book target) "\")")
                       "(include-book \"centaur/fty/top\" :dir :system)"
                       ""))
                evs state)))
