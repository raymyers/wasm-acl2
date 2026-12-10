; FTY types for the whole syntax, for the style :idiom
; (plan/wasm3-translation-refactor T3 S2). Moved from the prototype
; translate/idiom/fty/gen (T1), which wrote one recursive group at a time.
;
; Run between the main translator's two phases, by `make gen SPEC=3.0
; STYLE=idiom` (il2acl2/run-idiom.lsp; fty-idiom at the end of this file):
; the types go into the parts of the idiom output at their IL position, in
; its package (W<major>S), and take the generated recognizers' names (T3
; S3b), so the rules' type tests call them. The package imports ACL2's
; exports and the standard names (B*, DEFINE, ...), minus every name the
; generated code or the types define or use.
;
; Every syntax definition without parameters becomes a fixtype:
;   - a variant with tagged cases: DEFTAGSUM :layout :list;
;   - one atom-free case of several fields (a bare list): DEFPROD :layout :list;
;   - a record: a one-product DEFFLEXSUM;
;   - an alias of one of those: DEFFIXTYPE naming its functions;
;   - anything else (elided newtypes such as uN, aliases of primitives, of
;     parameterized instances or of iterations): a leaf, a fixtype of the
;     generated recognizer (or of NAME-P/FTY, a guard-T wrapper, when its
;     guards are not verified), with its basic fact (natp-when-u32-p, ...).
; An enumeration's recognizer is enabled, as the generated one was.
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

; A type's recognizer: the generated one's name (VAL-P, STATE-P), which its
; FTY type takes over or, for a leaf, keeps. A type named with ^R says so by
; :PRED (pred-opt).
(defun type-pred (id cx) (gsym (tbl-name :typ id cx)))

; The recognizer of a type's fixtype: a leaf whose generated recognizer's
; guards are not verified has NAME-P/FTY (cx :fty-wrapped, leaf-events).
(defun fixtype-pred (id cx)
  (if (member-equal id (cx-get :fty-wrapped cx))
      (gsym (concatenate 'string (tbl-name :typ id cx) "/FTY"))
    (type-pred id cx)))

(defun pred-opt (id cx)
  (and (not (equal (fty-base id cx) (typ-base id cx)))
       (list :pred (type-pred id cx))))

;
; Since the old-style output is gone from the repository, the answers of
; its recognizers are a record, config/wasm-<v>-witness.lsp (target
; :witness-file): the values each recognizer accepted, and the recognizers
; whose guards were verified. A value that is not in the record counts as
; rejected, so a witness taken from the record is one the recognizer
; accepted; a type the record does not cover ends in :no-witness. With
; target :witness-pkg (a package whose recognizers are loaded) the answers
; are computed and logged, and :witness-out names the file to write them to.

; The recognizer of type NAME: a symbol to run (:witness-pkg), else the
; name, to look up in the record.
(defun wit-sym (name cx)
  (if (cx-get :witness-pkg cx) (intern$ name (cx-get :witness-pkg cx)) name))
(defun wit-name (pred) (if (symbolp pred) (symbol-name pred) pred))

; (mv accepted state)
(defun wit-accepts (pred val state)
  (if (stringp pred)
      (mv (if (hons-get (hons-copy (cons pred val)) (f-get-global 'il2acl2-witness state)) t nil) state)
    (mv-let (erp r state)
      (trans-eval (list pred (list 'quote val)) 'il2acl2-fty state t)
      (if (and (not erp) (cdr r))
          (let ((state (f-put-global 'il2acl2-witness-log
                                     (cons (cons (symbol-name pred) val) (f-get-global 'il2acl2-witness-log state))
                                     state)))
            (mv t state))
        (mv nil state)))))

; (mv verified state): the guards of the recognizer were verified
(defun wit-compliant (pred state)
  (if (stringp pred)
      (mv (if (member-equal pred (f-get-global 'il2acl2-witness-compliant state)) t nil) state)
    (if (eq (acl2::getpropc pred 'acl2::symbol-class nil (w state)) :common-lisp-compliant)
        (let ((state (f-put-global 'il2acl2-witness-compliant
                                   (add-to-set-equal (symbol-name pred) (f-get-global 'il2acl2-witness-compliant state))
                                   state)))
          (mv t state))
      (mv nil state))))

(defun wit-pairs-alist (l acc)
  (if (endp l) acc (wit-pairs-alist (cdr l) (hons-acons (hons-copy (car l)) t acc))))

; before the types are made: load the record, or start the log
(defun wit-init (target state)
  (mv-let (erp rec state)
    (if (tgt :witness-pkg target) (mv nil nil state)
      (mv-let (erp objs state) (read-il-file (tgt :witness-file target) state)
        (mv erp (car objs) state)))
    (if erp (mv erp state)
      (let* ((state (f-put-global 'il2acl2-witness (wit-pairs-alist (cadr (member :accepted rec)) nil) state))
             (state (f-put-global 'il2acl2-witness-compliant (cadr (member :compliant rec)) state))
             (state (f-put-global 'il2acl2-witness-log nil state)))
        (mv nil state)))))

(defun wit-print (l ch state)
  (if (endp l) state
    (let ((state (fms! " ~x0~%" (list (cons #\0 (car l))) ch state nil)))
      (wit-print (cdr l) ch state))))

; after: write the log (target :witness-out, with :witness-pkg)
(defun wit-write (target state)
  (if (not (and (tgt :witness-pkg target) (tgt :witness-out target))) state
    (mv-let (ch state) (open-output-channel (tgt :witness-out target) :character state)
      (let* ((state (princ$ "; GENERATED: the answers of the old-style output's recognizers that the" ch state))
             (state (newline ch state))
             (state (princ$ "; FTY types' witnesses were found with (il2acl2/fty.lisp). Do not edit." ch state))
             (state (newline ch state))
             (state (princ$ "(:accepted (" ch state))
             (state (newline ch state))
             (state (wit-print (remove-duplicates-equal (reverse (f-get-global 'il2acl2-witness-log state))) ch state))
             (state (princ$ ") :compliant (" ch state))
             (state (newline ch state))
             (state (wit-print (reverse (f-get-global 'il2acl2-witness-compliant state)) ch state))
             (state (princ$ "))" ch state))
             (state (newline ch state)))
        (close-output-channel ch state)))))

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
    (mv-let (ok state) (wit-accepts pred (car vals) state)
      (mv-let (rest state) (filter-accepted pred (cdr vals) state)
        (mv (if ok (cons (car vals) rest) rest) state)))))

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
  (declare (irrelevant args))
  (if (endp vals) (mv nil nil state)
    (mv-let (ok state) (wit-accepts pred (car vals) state)
      (if ok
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

(defun leaf-events (id wit verified cx)
  ;; the fixtype of the generated recognizer NAME-P, which stays, and its
  ;; basic fact. FTY needs a guard-verified recognizer: when today's twin's
  ;; guards are not verified (u32: un has none), the fixtype's is
  ;; NAME-P/FTY, NAME-P through EC-CALL (disabled).
  (let* ((name (fty-base id cx)) (x (fsym "X")) (gen (type-pred id cx))
         (pred (if verified gen (fixtype-pred id cx)))
         (fact (typ-fact id 8 cx)))
    (append (and (not verified)
                 (list (list 'defun pred (list x)
                             (list 'declare (list 'xargs :guard t))
                             (list 'ec-call (list gen x)))
                       (list 'in-theory (list 'disable pred))))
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
       (mv-let (compliant state) (wit-compliant (wit-sym (tbl-name :typ (car ids) cx) cx) state)
        (mv-let (evs errs state) (leaves-events (cdr ids) cx state)
          (cond (found (mv (append (leaf-events (car ids) wit compliant cx)
                                   evs)
                           errs state))
                (t (mv evs (cons (list :no-leaf-witness (car ids)) errs) state)))))))))

(defun list-event (spec cx)
  (list (ftysym "DEFLIST") (fsym (spec-name spec cx))
        :elt-type (fsym (fty-base (second spec) cx)) :true-listp t))

(defun opt-events (spec cx)
  ;; an option x? is nil or (v)
  (let* ((name (spec-name spec cx))
         (elt (if (eq (car spec) :opt) (fixtype-pred (second spec) cx)
                (fs (fty-base (second spec) cx) "-LIST-P")))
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
                (mv (list* (ftysym "DEFFLEXSUM") (fsym name) :xvar (xvar)
                          (append (pred-opt id cx)
                           (list
                          (append (list (intern$ name "KEYWORD")
                                        :shape (list* 'and (list 'consp x) (list 'eq (list 'car x) :%rec)
                                                      (list 'true-listp (list 'cdr x))
                                                      (list 'eql (list 'len (list 'cdr x)) (len ilfs))
                                                      (rec-shape ilfs 1 x))
                                        :fields flexfs
                                        :ctor-body (list* 'list :%rec (rec-ctor ilfs fs))
                                        :type-name (fsym name))
                                  (and (not (equal req t)) (list :require req))))))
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
                                     :layout :list :xvar (xvar) (append (pred-opt id cx) (cddr p))))
                       specs errs cx state)))
          (otherwise
           (mv-let (ps specs errs cx state) (fty-cases (cdr dt) pred grp cx state)
             (mv (list* (ftysym "DEFTAGSUM") (fsym (fty-base id cx)) :layout :list :xvar (xvar)
                        (append (pred-opt id cx) ps))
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
                  :pred (type-pred tgt cx) :fix (fs b "-FIX") :equiv (fs b "-EQUIV"))
            (alias-events (cdr ids) cx)))))

(defun list-names (evs)
  ;; the names of the deflists among EVS
  (cond ((endp evs) nil)
        ((eq (car (car evs)) (ftysym "DEFLIST")) (cons (ev-name (car evs)) (list-names (cdr evs))))
        (t (list-names (cdr evs)))))

; An enumeration: a sum whose cases have no fields (inn: I32 | I64). Its FTY
; recognizer is enabled after it, as the generated one was, so that guard
; proofs still see its cases (UNOP_-P: (INN-P x) gives $SIZENN's guard).
(defun no-field-cases (cs)
  (or (endp cs) (and (endp (case-binds (car cs))) (no-field-cases (cdr cs)))))

(defun enum-p (id cx)
  (let ((dt (typ-deftyp id cx)))
    (and (eq (typ-kind id cx) :sum) (no-field-cases (cdr dt)))))

(defun enum-enables (ids cx)
  (cond ((endp ids) nil)
        ((enum-p (car ids) cx)
         (cons (list 'in-theory (list 'enable (type-pred (car ids) cx))) (enum-enables (cdr ids) cx)))
        (t (enum-enables (cdr ids) cx))))

; Record reads (T3 S4): for each field of a record, a theorem that its FTY
; accessor is the literal translation's read when the value has the type,
;   (implies (context-p x) (equal (context->locals x) (%get-field x :locals))),
; with two local lemmas about LEN that the record's shape test needs.
(defun rec-bridge-thms (ilfs name pred x)
  (if (endp ilfs) nil
    (let* ((f (rec-field-name (second (car ilfs))))
           (acc (fs name "->" f)))
      (cons (list 'defthm (fs name "->" f "-IS-GET-FIELD")
                  (list 'implies (list pred x)
                        (list 'equal (list acc x)
                              (list (gsym "%GET-FIELD") x (tag-kw (second (car ilfs))))))
                  :hints (list (list "Goal" :in-theory (list 'enable pred (fs name "->" f "$INLINE")
                                                             (gsym "%GET-FIELD"))))
                  :rule-classes nil)
            (rec-bridge-thms (cdr ilfs) name pred x)))))

(defun rec-bridge-events (ids cx)
  (cond ((endp ids) nil)
        ((eq (typ-kind (car ids) cx) :rec)
         (let* ((x (fsym "X")) (c (fsym "C")) (d (fsym "D")) (len 'acl2::len))
           (cons (list* 'encapsulate nil
                        (list 'local (list 'defthm (fsym "%REC-LEN-PLUS")
                                           (list 'implies (list 'and (list 'syntaxp (list 'quotep c))
                                                                (list 'syntaxp (list 'quotep d))
                                                                (list 'acl2-numberp c) (list 'acl2-numberp d))
                                                 (list 'equal (list 'equal (list '+ c (list len x)) d)
                                                       (list 'equal (list len x) (list '- d c))))))
                        (list 'local (list 'defthm (fsym "%REC-LEN-1")
                                           (list 'equal (list 'equal (list len x) 1)
                                                 (list 'and (list 'consp x) (list 'atom (list 'cdr x))))))
                        (rec-bridge-thms (cdr (typ-deftyp (car ids) cx)) (fty-base (car ids) cx)
                                         (type-pred (car ids) cx) x))
                 (rec-bridge-events (cdr ids) cx))))
        (t (rec-bridge-events (cdr ids) cx))))

; A record read the compiler marked, (:%REC-ACCESS id e kw) (compile.lisp,
; exp-record-id), becomes the FTY accessor when the record has an FTY type
; (cx :fty-kinds), else the literal read again.
(defun rec-field-atom (fs kw)
  (cond ((endp fs) nil)
        ((equal (tag-kw (second (car fs))) kw) (second (car fs)))
        (t (rec-field-atom (cdr fs) kw))))

(defun resolve-rec-access (x kinds cx)
  (cond ((atom x) x)
        ((gsym-p x) x)
        ((and (eq (car x) :%rec-access) (true-listp x) (= (len x) 4))
         (let* ((id (second x)) (a (resolve-rec-access (third x) kinds cx)) (kw (fourth x))
                (atom (rec-field-atom (cdr (typ-deftyp id cx)) kw)))
           (if (and atom (eq (cdr (assoc-equal id kinds)) :rec))
               (list (gsym (concatenate 'string (fty-base id cx) "->" (rec-field-name atom))) a)
             (list (gsym "%GET-FIELD") a kw))))
        (t (cons (resolve-rec-access (car x) kinds cx) (resolve-rec-access (cdr x) kinds cx)))))

(defun count-get-field (x)
  (cond ((atom x) 0)
        ((and (gsym-p (car x)) (equal (cdr (car x)) "%GET-FIELD")) (+ 1 (count-get-field (cdr x))))
        ((gsym-p x) 0)
        (t (+ (count-get-field (car x)) (count-get-field (cdr x))))))

(defun count-rec-access (x)
  (cond ((atom x) 0)
        ((eq (car x) :%rec-access) (+ 1 (count-rec-access (cddr x))))
        (t (+ (count-rec-access (car x)) (count-rec-access (cdr x))))))

(defun unverified-leaves (ids cx state)
  ;; the leaves whose generated recognizer (today's twin) has unverified guards
  (cond ((endp ids) nil)
        ((let ((pred (wit-sym (tbl-name :typ (car ids) cx) cx)))
           ;; (no log here: LEAVES-EVENTS asks, and logs, for every leaf)
           (if (stringp pred)
               (member-equal pred (f-get-global 'il2acl2-witness-compliant state))
             (eq (acl2::getpropc pred 'acl2::symbol-class nil (w state)) :common-lisp-compliant)))
         (unverified-leaves (cdr ids) cx state))
        (t (cons (car ids) (unverified-leaves (cdr ids) cx state)))))

; Lists the guards need (T3 S3d): X-LIST for each X* that a function's
; recorded formal types name (cx :fn-types; typevar* has no field of that
; type), made after X's unit when no field made it before.
(defun wanted-list-ids (tys acc)
  (cond ((atom tys) acc)
        ((and (consp (car tys)) (equal (sym-name (car (car tys))) "ITER") (true-listp (car tys))
              (= (len (car tys)) 3) (atom-is (third (car tys)) "LIST")
              (is (second (car tys)) "VAR") (true-listp (second (car tys))) (= (len (second (car tys))) 2)
              (stringp (second (second (car tys)))))
         (wanted-list-ids (cdr tys) (add-to-set-equal (second (second (car tys))) acc)))
        (t (wanted-list-ids (cdr tys) acc))))

(defun fn-types-list-ids (fntypes acc)
  (if (atom fntypes) acc
    (fn-types-list-ids (cdr fntypes) (wanted-list-ids (cdr (car fntypes)) acc))))

(defun wanted-lists (ids cx)
  ;; (mv events cx): the wanted lists of IDS not made yet
  (cond ((endp ids) (mv nil cx))
        ((and (member-equal (car ids) (cx-get :fty-want-lists cx))
              (not (member-equal (spec-name (list :list (car ids)) cx) (cx-get :fty-made cx))))
         (let ((ev (list-event (list :list (car ids)) cx))
               (cx (cx-put :fty-made (cons (spec-name (list :list (car ids)) cx) (cx-get :fty-made cx)) cx)))
           (mv-let (rest cx) (wanted-lists (cdr ids) cx)
             (mv (cons ev rest) cx))))
        (t (wanted-lists (cdr ids) cx))))

(defun fty-unit (ids cx state)
  (let* ((cx (note-kinds ids cx))
         (cx (cx-put :fn (concatenate 'string (fty-base (car ids) cx) "-FTY") cx))
         (cx (cx-put :aux nil (cx-put :n 0 (cx-put :tparams nil cx))))
         (leaves (ids-of-kinds ids '(:leaf) cx))
         (grp (ids-of-kinds ids '(:sum :prod :rec) cx)))
    (mv-let (levs lerrs state) (leaves-events leaves
                                              (cx-put :fty-wrapped (append (unverified-leaves leaves cx state)
                                                                           (cx-get :fty-wrapped cx))
                                                      cx)
                                              state)
      (let* ((cx (cx-put :fty-wrapped (append (unverified-leaves leaves cx state) (cx-get :fty-wrapped cx)) cx))
             (cx (cx-put :fty-defined (append leaves (cx-get :fty-defined cx)) cx)))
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
                  (mv-let (wanted cx) (wanted-lists (append leaves grp aliases) cx)
                    (mv (append levs (reverse (cx-get :aux cx)) needed gevs (enum-enables grp cx)
                                (rec-bridge-events grp cx)
                                (alias-events aliases cx)
                                wanted)
                        (append lerrs errs gerrs)
                        cx state)))))))))))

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

; (mv units errs cx state), units = ((ids . events) ...) in IL order.
(defun fty-units (units cx state)
  (if (endp units) (mv nil nil cx state)
    (mv-let (evs errs cx state) (fty-unit (car units) cx state)
      (mv-let (us errs2 cx state) (fty-units (cdr units) cx state)
        (mv (cons (cons (car units) evs) us) (append errs errs2) cx state)))))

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

(defun fsyms-to-gsyms (x)
  ;; one package for both: the FTY names become generated names
  (cond ((fsym-p x) (gsym (cdr x)))
        ((consp x) (cons (fsyms-to-gsyms (car x)) (fsyms-to-gsyms (cdr x))))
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

;; --- Inversion lemmas and rule guards (T3 S3c) ---------------------------
;;
;; The rules take values apart by CASE-MATCH patterns (car/cdr), and FTY's
;; recognizers are disabled. A guard proof that needs a field's type, such as
;; (natp x) for (:LOCAL.SET x) of an (instr-p i), gets it from an inversion
;; lemma, one per field of each tagged case, as a forward-chaining rule:
;;   (implies (and (instr-variable-p x) (equal (car x) :local.set))
;;            (localidx-p/fty (car (cdr x))))
;; and, for a sum split into families (instr), one per tag saying which
;; family's recognizer holds. Each is proved by opening the recognizer once;
;; a lemma that does not prove within the step limit is left out (:or).

;; fixtype name (string) -> its recognizer (fsym or gsym), from the events
(defun opt-value (k l)
  (cond ((or (atom l) (atom (cdr l))) nil)
        ((eq (car l) k) (cadr l))
        (t (opt-value k (cddr l)))))

(defun kw-opts-end (l)
  ;; the elements of L after its leading keyword options
  (if (and (consp l) (keywordp (car l)) (consp (cdr l))) (kw-opts-end (cddr l)) l))

(defun pred-map (evs acc)
  (cond ((atom evs) acc)
        ((atom (car evs)) (pred-map (cdr evs) acc))
        ((eq (car (car evs)) (ftysym "DEFTYPES")) (pred-map (cdr evs) (pred-map (cddr (car evs)) acc)))
        ((member-eq (car (car evs)) (list (ftysym "DEFTAGSUM") (ftysym "DEFFLEXSUM") (ftysym "DEFPROD")
                                          (ftysym "DEFLIST")))
         (let ((name (cdr (second (car evs)))))
           (pred-map (cdr evs) (acons name (or (opt-value :pred (cddr (car evs))) (fs name "-P")) acc))))
        ((eq (car (car evs)) (ftysym "DEFFIXTYPE"))
         (pred-map (cdr evs) (acons (cdr (second (car evs))) (opt-value :pred (cddr (car evs))) acc)))
        (t (pred-map (cdr evs) acc))))

(defun subst-xvar (body x)
  (cond ((equal body (xvar)) x)
        ((atom body) body)
        (t (cons (subst-xvar (car body) x) (subst-xvar (cdr body) x)))))

;; T3 (2026-12-09): a plain DEFTHM. Until then each lemma was one alternative
;; of a (make-event '(:or (with-prover-step-limit 200000 ...) (value-triple
;; '(:not-proved name)))), five more lines each; all 400 of the 3.0 output
;; are proved. A lemma that fails now stops the certification of its book.
(defun inv-lemma (name pred tag concl)
  (let ((x (fsym "X")))
    (list 'defthm name
          (list 'implies (list 'and (list pred x) (list 'equal (list 'car x) tag))
                concl)
          :rule-classes (list (list :forward-chaining :trigger-terms (list (list pred x))))
          :hints (list (list "Goal" :expand (list (list pred x)))))))

(defun inv-lemma-p (ev)
  (and (consp ev) (eq (car ev) 'defthm) (true-listp ev) (= (len ev) 7)
       (eq (fourth ev) :rule-classes)
       (consp (fifth ev)) (consp (car (fifth ev)))
       (eq (car (car (fifth ev))) :forward-chaining)))

(defun tagsum-field-lemmas (sum pred tag fields i pmap)
  ;; fields (sym [type] ...) of case TAG, at (car (cdr^(i+1) x))
  (if (atom fields) nil
    (let* ((f (car fields))
           (ty (and (consp f) (consp (cdr f)) (fsym-p (cadr f)) (cdr (assoc-equal (cdr (cadr f)) pmap)))))
      (append (and ty (list (inv-lemma (fs sum "-" (symbol-name tag) "-" (cdr (car f)) "-TYPE")
                                       pred tag
                                       (list ty (list 'car (cdr-n (1+ i) (fsym "X")))))))
              (tagsum-field-lemmas sum pred tag (cdr fields) (1+ i) pmap)))))

(defun tagsum-lemmas (sum pred prods pmap)
  (cond ((atom prods) nil)
        ((and (consp (car prods)) (keywordp (car (car prods))) (consp (cdr (car prods))))
         (append (tagsum-field-lemmas sum pred (car (car prods)) (cadr (car prods)) 0 pmap)
                 (tagsum-lemmas sum pred (cdr prods) pmap)))
        (t (tagsum-lemmas sum pred (cdr prods) pmap))))

(defun tags-of-prods (prods)
  (cond ((atom prods) nil)
        ((and (consp (car prods)) (keywordp (car (car prods))))
         (cons (car (car prods)) (tags-of-prods (cdr prods))))
        (t (tags-of-prods (cdr prods)))))

(defun family-join-lemmas (sum pred fpred tags)
  (if (atom tags) nil
    (cons (inv-lemma (fs sum "-" (symbol-name (car tags)) "-FAMILY") pred (car tags) (list fpred (fsym "X")))
          (family-join-lemmas sum pred fpred (cdr tags)))))

(defun flex-direct-tag (prod)
  ;; TAG of a product whose :cond is (and (consp x) (eq (car x) TAG)), else nil
  (let ((c (opt-value :cond (cdr prod))))
    (and (consp c) (eq (car c) 'and) (equal (len c) 3)
         (equal (third c) (list 'eq (list 'car (xvar)) (car prod)))
         (car prod))))

(defun flex-field-lemmas (sum pred tag fields pmap)
  (if (atom fields) nil
    (let* ((f (car fields)) (opts (and (consp f) (cdr f)))
           (ty (and (fsym-p (opt-value :type opts)) (cdr (assoc-equal (cdr (opt-value :type opts)) pmap))))
           (body (opt-value :acc-body opts)))
      (append (and ty body (not (equal body (xvar)))
                   (list (inv-lemma (fs sum "-" (symbol-name tag) "-" (cdr (car f)) "-TYPE")
                                    pred tag (list ty (subst-xvar body (fsym "X"))))))
              (flex-field-lemmas sum pred tag (cdr fields) pmap)))))

(defun flex-lemmas (sum pred prods pmap famtags)
  (cond ((atom prods) nil)
        ((not (consp (car prods))) (flex-lemmas sum pred (cdr prods) pmap famtags))
        (t (let* ((p (car prods)) (tag (flex-direct-tag p))
                  (fields (opt-value :fields (cdr p)))
                  (f1 (and (consp fields) (null (cdr fields)) (car fields)))
                  (fam (and f1 (equal (opt-value :acc-body (cdr f1)) (xvar))
                            (fsym-p (opt-value :type (cdr f1))) (cdr (opt-value :type (cdr f1))))))
             (append (cond (tag (flex-field-lemmas sum pred tag fields pmap))
                           (fam (family-join-lemmas sum pred (cdr (assoc-equal fam pmap))
                                                    (cdr (assoc-equal fam famtags))))
                           (t nil))
                     (flex-lemmas sum pred (cdr prods) pmap famtags))))))

(defun ev-tags (evs acc)
  ;; deftagsum name -> its tags
  (cond ((atom evs) acc)
        ((atom (car evs)) (ev-tags (cdr evs) acc))
        ((eq (car (car evs)) (ftysym "DEFTYPES")) (ev-tags (cdr evs) (ev-tags (cddr (car evs)) acc)))
        ((eq (car (car evs)) (ftysym "DEFTAGSUM"))
         (ev-tags (cdr evs) (acons (cdr (second (car evs))) (tags-of-prods (kw-opts-end (cddr (car evs)))) acc)))
        (t (ev-tags (cdr evs) acc))))

(defun inversion-lemmas (evs pmap famtags)
  (cond ((atom evs) nil)
        ((atom (car evs)) (inversion-lemmas (cdr evs) pmap famtags))
        ((eq (car (car evs)) (ftysym "DEFTYPES"))
         (append (inversion-lemmas (cddr (car evs)) pmap famtags) (inversion-lemmas (cdr evs) pmap famtags)))
        ((eq (car (car evs)) (ftysym "DEFTAGSUM"))
         (let* ((name (cdr (second (car evs)))) (pred (cdr (assoc-equal name pmap))))
           (append (tagsum-lemmas name pred (kw-opts-end (cddr (car evs))) pmap)
                   (inversion-lemmas (cdr evs) pmap famtags))))
        ((eq (car (car evs)) (ftysym "DEFFLEXSUM"))
         (let* ((name (cdr (second (car evs)))) (pred (cdr (assoc-equal name pmap))))
           (append (flex-lemmas name pred (kw-opts-end (cddr (car evs))) pmap famtags)
                   (inversion-lemmas (cdr evs) pmap famtags))))
        (t (inversion-lemmas (cdr evs) pmap famtags))))

(defun add-inversions (units pmap famtags)
  ;; units ((ids . evs) ...): each unit's lemmas after its events
  (if (atom units) nil
    (cons (append (car units) (inversion-lemmas (cdr (car units)) pmap famtags))
          (add-inversions (cdr units) pmap famtags))))

(defun remove-if-not-make-event (evs)
  (cond ((atom evs) nil)
        ((inv-lemma-p (car evs)) (cons (car evs) (remove-if-not-make-event (cdr evs))))
        (t (remove-if-not-make-event (cdr evs)))))

(defun count-make-events (units)
  (if (atom units) 0
    (+ (len (remove-if-not-make-event (cdr (car units)))) (count-make-events (cdr units)))))

;; Guards: a function the compiler recorded (cx :fn-types, compile.lisp
;; record-fn-types) gets (declare (xargs :guard (and (context-p c) ...))),
;; one conjunct per formal whose IL type has a recognizer: a primitive type,
;; a type with a fixtype, or a list or option of one. A formal %FUEL (fuel
;; groups) is a natural number.
(defun guard-conjunct (ty v pmap cx)
  (cond ((null ty) nil)
        ((atom-is ty "BOOL") (list 'booleanp v))
        ((atom-is ty "NAT") (list 'natp v))
        ((atom-is ty "INT") (list 'integerp v))
        ((atom-is ty "RAT") (list 'rationalp v))
        ((atom-is ty "TEXT") (list 'stringp v))
        ((var-noargs-p ty cx)
         (let ((p (and (tbl-name :typ (second ty) cx)
                       (cdr (assoc-equal (fty-base (second ty) cx) pmap)))))
           (and p (list p v))))
        ((and (nodep ty "ITER" 2) (var-noargs-p (second ty) cx) (tbl-name :typ (second (second ty)) cx)
              (or (atom-is (third ty) "LIST") (atom-is (third ty) "OPT")))
         (let ((p (cdr (assoc-equal (spec-name (list (if (atom-is (third ty) "LIST") :list :opt) (second (second ty))) cx)
                                    pmap))))
           (and p (list p v))))
        (t nil)))

(defun guard-conjuncts (formals tys pmap cx)
  (cond ((atom formals) nil)
        ((equal formals nil) nil)
        (t (let ((c (if (equal (car formals) (gsym "%FUEL"))
                        (list 'natp (car formals))
                      (and (consp tys) (guard-conjunct (car tys) (car formals) pmap cx)))))
             (append (and c (list c))
                     (guard-conjuncts (cdr formals) (and (consp tys) (cdr tys)) pmap cx))))))

(defun strip-suffix (suf s)
  (and (< (length suf) (length s))
       (equal (subseq s (- (length s) (length suf)) (length s)) suf)
       (subseq s 0 (- (length s) (length suf)))))

(defun fn-types-of (name fntypes)
  (or (assoc-equal name fntypes)
      (let ((b (strip-suffix "/%F" name))) (and b (assoc-equal b fntypes)))))

(defun guarded-defun (d fntypes pmap cx)
  ;; (mv defun added-p)
  (let ((e (and (consp d) (eq (car d) 'defun) (true-listp d) (gsym-p (second d))
                (fn-types-of (cdr (second d)) fntypes))))
    (if (not e) (mv d nil)
      (let ((cs (guard-conjuncts (third d) (cdr e) pmap cx)))
        (if (endp cs) (mv d nil)
          (let ((g (list 'declare (list 'xargs :guard (fsyms-to-gsyms (if (endp (cdr cs)) (car cs) (cons 'and cs)))))))
            (mv (if (and (consp (fourth d)) (eq (car (fourth d)) 'declare))
                    (list* 'defun (second d) (third d) (fourth d) g (nthcdr 4 d))
                  (list* 'defun (second d) (third d) g (nthcdr 3 d)))
                t)))))))

(defun guarded-defuns (ds fntypes pmap cx n)
  (if (atom ds) (mv nil n)
    (mv-let (d1 added) (guarded-defun (car ds) fntypes pmap cx)
      (mv-let (rest n) (guarded-defuns (cdr ds) fntypes pmap cx (if added (1+ n) n))
        (mv (cons d1 rest) n)))))

(defun guarded-event (ev fntypes pmap cx n)
  (cond ((and (consp ev) (eq (car ev) 'defun)) (guarded-defuns (list ev) fntypes pmap cx n))
        ((and (consp ev) (eq (car ev) 'mutual-recursion))
         (mv-let (ds n) (guarded-defuns (cdr ev) fntypes pmap cx n) (mv (list (cons 'mutual-recursion ds)) n)))
        (t (mv (list ev) n))))

(defun guarded-events (evs fntypes pmap cx n)
  (if (atom evs) (mv nil n)
    (mv-let (e1 n) (guarded-event (car evs) fntypes pmap cx n)
      (mv-let (rest n) (guarded-events (cdr evs) fntypes pmap cx n)
        (mv (append e1 rest) n)))))

(defun guarded-parts (parts fntypes pmap cx n)
  (if (atom parts) (mv nil n)
    (mv-let (evs n) (guarded-events (cdr (car parts)) fntypes pmap cx n)
      (mv-let (rest n) (guarded-parts (cdr parts) fntypes pmap cx n)
        (mv (cons (cons (car (car parts)) evs) rest) n)))))

; --- The types in the parts (T3 S3b) --------------------------------------
;
; Runs after the main translator's phase 1 (emit.lisp), which left the parts
; in state global IL2ACL2-GEN. The target has the main run's fields and
; :witness-pkg (today's package, loaded), :fragments, :vars and
; :idiom-config (files). The FTY events of each unit (a syntax definition or
; a recursive group) go into the part at the unit's IL position, in the
; package of the generated code:
;   - the generated recognizer of a sum, a product or a record (and its
;     helpers NAME-P/ITERn) is dropped: its FTY type defines NAME-P, so the
;     rules' type tests call the FTY recognizer;
;   - the recognizer of a leaf or an alias stays, and its fixtype follows it;
;   - a recursive group's other members (a leaf such as resulttype) stay, as
;     their own events, before the group's FTY events;
;   - the unit's events go after the last event that defines one of its
;     recognizers, as one (:%FTY-UNIT . events) that the writer emits as it
;     is, with guards verified (emit.lisp, wrap-try-logic).
; Then package.lsp is written again: the package also leaves out the names
; the types define or FTY may derive from a type name.

(defun ev-defun-names (ev)
  ;; the names (strings) of the defuns of a generated event
  (cond ((and (consp ev) (eq (car ev) 'defun) (gsym-p (cadr ev))) (list (cdr (cadr ev))))
        ((and (consp ev) (eq (car ev) 'mutual-recursion))
         (if (atom (cdr ev)) nil
           (append (ev-defun-names (cadr ev)) (ev-defun-names (cons 'mutual-recursion (cddr ev))))))
        (t nil)))

(defun helper-of-any-p (name recs)
  ;; NAME is R/... for some R in RECS (INSTR-P/ITER2)
  (let ((i (search "/" name)))
    (and i (member-equal (subseq name 0 i) recs) t)))

(defun dropped-name-p (name recs)
  (or (member-equal name recs) (helper-of-any-p name recs)))

(defun kept-defuns (defs recs)
  (cond ((endp defs) nil)
        ((and (consp (car defs)) (eq (car (car defs)) 'defun)
              (dropped-name-p (cdr (cadr (car defs))) recs))
         (kept-defuns (cdr defs) recs))
        (t (cons (car defs) (kept-defuns (cdr defs) recs)))))

(defun dropped-of (names recs)
  (cond ((endp names) nil)
        ((dropped-name-p (car names) recs) (cons (car names) (dropped-of (cdr names) recs)))
        (t (dropped-of (cdr names) recs))))

(defun event-without (ev recs)
  ;; EV without its dropped defuns: a list of 0 or 1 events
  (let ((names (ev-defun-names ev)))
    (cond ((null (dropped-of names recs)) (list ev))
          ((eq (car ev) 'defun) nil)
          (t (let ((kept (kept-defuns (cdr ev) recs)))
               (cond ((endp kept) nil)
                     ((endp (cdr kept)) (list (car kept)))
                     (t (list (cons 'mutual-recursion kept)))))))))

; Where each recognizer is defined: alist name -> (i . j), part i, event j.
(defun pairlis-sites (names site acc)
  (if (endp names) acc (pairlis-sites (cdr names) site (acons (car names) site acc))))

(defun def-sites-evs (evs i j acc)
  (if (endp evs) acc
    (def-sites-evs (cdr evs) i (1+ j)
      (let ((names (ev-defun-names (car evs))))
        (pairlis-sites names (cons i j) acc)))))

(defun def-sites (parts i acc)
  (if (endp parts) acc
    (def-sites (cdr parts) (1+ i) (def-sites-evs (cdr (car parts)) i 0 acc))))

(defun site< (a b) (or (< (car a) (car b)) (and (= (car a) (car b)) (< (cdr a) (cdr b)))))

(defun last-site (names sites best)
  (if (endp names) best
    (let ((s (cdr (assoc-equal (car names) sites))))
      (last-site (cdr names) sites (if (and s (or (null best) (site< best s))) s best)))))

(defun unit-recs (ids cx)
  (if (endp ids) nil (cons (tbl-name :typ (car ids) cx) (unit-recs (cdr ids) cx))))

; (mv anchored errs): ((site . events) ...) for the units with events
(defun anchor-units (units sites cx)
  (if (endp units) (mv nil nil)
    (mv-let (rest errs) (anchor-units (cdr units) sites cx)
      (let* ((u (car units)) (site (last-site (unit-recs (car u) cx) sites nil)))
        (cond ((endp (cdr u)) (mv rest errs))
              ((null site) (mv rest (cons (list :no-generated-recognizer (car u)) errs)))
              (t (mv (cons (cons site (cdr u)) rest) errs)))))))

(defun unit-evs-at (site anchored)
  (cond ((endp anchored) nil)
        ((equal (car (car anchored)) site)
         (cons (cons :%fty-unit (cdr (car anchored))) (unit-evs-at site (cdr anchored))))
        (t (unit-evs-at site (cdr anchored)))))

(defun splice-evs (evs i j recs anchored)
  (if (endp evs) nil
    (append (event-without (car evs) recs)
            (unit-evs-at (cons i j) anchored)
            (splice-evs (cdr evs) i (1+ j) recs anchored))))

(defun splice-parts (parts i recs anchored)
  (if (endp parts) nil
    (cons (cons (car (car parts)) (splice-evs (cdr (car parts)) i 0 recs anchored))
          (splice-parts (cdr parts) (1+ i) recs anchored))))

(defun recs-of-kinds (kinds ks cx)
  ;; the recognizer names of the types of kinds KS
  (cond ((endp kinds) nil)
        ((member-eq (cdr (car kinds)) ks)
         (cons (tbl-name :typ (car (car kinds)) cx) (recs-of-kinds (cdr kinds) ks cx)))
        (t (recs-of-kinds (cdr kinds) ks cx))))

(defun all-unit-events (units)
  (if (endp units) nil (append (cdr (car units)) (all-unit-events (cdr units)))))

(defun helpers-only (names)
  (cond ((endp names) nil)
        ((search "/" (car names)) (cons (car names) (helpers-only (cdr names))))
        (t (helpers-only (cdr names)))))

(defun all-defun-names (evs)
  (if (endp evs) nil (append (ev-defun-names (car evs)) (all-defun-names (cdr evs)))))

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


; The imports of the idiom output's package before it leaves names out:
; ACL2's exports and the standard names (B*, DEFINE, ...).
(defun idiom-imports () (union-eq *fty-std-imports* *acl2-exports*))

(defun write-idiom-package (target clash rt-names state)
  (write-file
   (concatenate 'string (tgt :outdir target) "package.lsp")
   (list "; GENERATED by translate/il2acl2 -- do not edit."
         (concatenate 'string "; " (tgt :pkg target) ": the package of the generated WASM "
                      (tgt :version target) " semantics, style :idiom, with its FTY types.")
         "; It imports *acl2-exports* and B*, DEFINE and other standard names, minus"
         "; every name the generated code or the types define or bind, or FTY may"
         "; derive from a type name, plus the names rt/ defines (package WRT)."
         "(in-package \"ACL2\")")
   (list (list 'defpkg (tgt :pkg target)
               (list 'append
                     (list 'set-difference-eq
                           (list 'union-eq (list 'quote *fty-std-imports*) '*acl2-exports*)
                           (list 'quote (acl2::merge-sort-symbol< clash)))
                     (list 'quote (acl2::merge-sort-symbol< (remove-duplicates-eq (wrt-symbols rt-names)))))))
   state))

; --- Cross-check of the helpers' guards (T3 S3d) ----------------------------
;
; The compiler records the types of an iteration helper's formals from its
; own map of the variables in scope (compile.lisp, cx :var-ftypes). A wrong
; type there shows in no gate: the guard just does not verify. So each guard
; conjunct (PRED V) of a helper (cx :helper-fns) is derived here a second
; time, from the IL alone, and compared:
;   - a free variable V takes the type of the binder (exp "v" ty) of that
;     name in the helper's def or relation;
;   - a walked list %Li takes the type of the variable at the helper's call
;     site;
;   - an element variable takes the element type of its domain's variable;
;   - the counter of F/UPTOn is a natural number.
; What is shared with the compiler is only the name of a variable's symbol
; (var-sym) and the recognizer of a type (guard-conjunct). The binders are
; pooled per def or relation, not per rule: a conjunct agrees if it is the
; guard of one of the types the name has there, and it is counted as
; ambiguous if the name has more than one. A conjunct that is none of them is
; a mismatch, and fty-idiom fails.

(defun gc-binders (x acc)
  ;; every binder (exp "x" ty) in X: (name . ty), duplicates dropped
  (cond ((atom x) acc)
        ((and (is x "EXP") (true-listp x) (= (len x) 3) (stringp (second x)))
         (gc-binders (third x) (add-to-set-equal (cons (second x) (third x)) acc)))
        (t (gc-binders (cdr x) (gc-binders (car x) acc)))))

(defun gc-doms (x acc)
  ;; every (dom "x" (var "xs")) in X: (element name . domain name)
  (cond ((atom x) acc)
        ((and (is x "DOM") (true-listp x) (= (len x) 3) (stringp (second x))
              (is (third x) "VAR") (true-listp (third x)) (= (len (third x)) 2)
              (stringp (second (third x))))
         (add-to-set-equal (cons (second x) (second (third x))) acc))
        (t (gc-doms (cdr x) (gc-doms (car x) acc)))))

(defun gc-elt-types (elt src pool acc)
  ;; ACC with (ELT . T) for each type (iter T list/list1/opt) SRC has in POOL
  (cond ((endp pool) acc)
        ((and (equal (car (car pool)) src) (is (cdr (car pool)) "ITER")
              (true-listp (cdr (car pool))) (= (len (cdr (car pool))) 3)
              (or (atom-is (third (cdr (car pool))) "LIST") (atom-is (third (cdr (car pool))) "LIST1")
                  (atom-is (third (cdr (car pool))) "OPT")))
         (gc-elt-types elt src (cdr pool) (add-to-set-equal (cons elt (second (cdr (car pool)))) acc)))
        (t (gc-elt-types elt src (cdr pool) acc))))

(defun gc-add-elts (doms pool)
  (if (endp doms) pool
    (gc-add-elts (cdr doms) (gc-elt-types (car (car doms)) (cdr (car doms)) pool pool))))

(defun gc-close (doms pool fuel)
  ;; nested iterations: until nothing is added
  (let ((p2 (gc-add-elts doms pool)))
    (if (or (zp fuel) (equal (len p2) (len pool))) p2 (gc-close doms p2 (1- fuel)))))

(defun gc-pools (forms cx acc)
  ;; (function name . pool) for each def and relation, pool = ((name . ty) ...)
  (cond ((endp forms) acc)
        ((is (car forms) "REC") (gc-pools (cdr forms) cx (gc-pools (cdr (car forms)) cx acc)))
        ((and (or (is (car forms) "DEF") (is (car forms) "REL")) (stringp (second (car forms)))
              (tbl-name (if (is (car forms) "DEF") :def :rel) (second (car forms)) cx))
         (gc-pools (cdr forms) cx
                   (acons (tbl-name (if (is (car forms) "DEF") :def :rel) (second (car forms)) cx)
                          (gc-close (gc-doms (car forms) nil) (gc-binders (cddr (car forms)) nil) 8)
                          acc)))
        (t (gc-pools (cdr forms) cx acc))))

(defun gc-parent (name pools best)
  ;; the entry of POOLS whose function name is the longest N with NAME = N/...
  ;; (or N. ... for a specialized def)
  (cond ((endp pools) best)
        ((and (has-prefix (car (car pools)) name)
              (< (length (car (car pools))) (length name))
              (member (char name (length (car (car pools)))) '(#\/ #\.))
              (or (null best) (< (length (car best)) (length (car (car pools))))))
         (gc-parent name (cdr pools) (car pools)))
        (t (gc-parent name (cdr pools) best))))

(defun gc-types-of (v pool cx)
  ;; the types in POOL of the variables whose symbol is V
  (cond ((endp pool) nil)
        ((equal (var-sym (car (car pool)) cx) v)
         (add-to-set-equal (cdr (car pool)) (gc-types-of v (cdr pool) cx)))
        (t (gc-types-of v (cdr pool) cx))))

(defun gc-guards (types v pmap cx)
  ;; the guard conjunct of V for each of TYPES (a list1 as a list)
  (if (endp types) nil
    (let* ((ty (car types))
           (ty (if (and (is ty "ITER") (true-listp ty) (= (len ty) 3) (atom-is (third ty) "LIST1"))
                   (list (car ty) (second ty) 'list)
                 ty))
           (c (fsyms-to-gsyms (guard-conjunct ty v pmap cx)))
           (rest (gc-guards (cdr types) v pmap cx)))
      (if c (add-to-set-equal c rest) rest))))

(defun gc-defuns (evs)
  ;; the defuns of the events (those of a mutual recursion too)
  (cond ((atom evs) nil)
        ((and (consp (car evs)) (eq (car (car evs)) 'defun)) (cons (car evs) (gc-defuns (cdr evs))))
        ((and (consp (car evs)) (eq (car (car evs)) 'mutual-recursion))
         (append (gc-defuns (cdr (car evs))) (gc-defuns (cdr evs))))
        (t (gc-defuns (cdr evs)))))

(defun gc-guard-of (decls)
  ;; the conjuncts of the :guard among a defun's forms after the formals
  (cond ((atom decls) nil)
        ((and (consp (car decls)) (eq (car (car decls)) 'declare) (consp (cdr (car decls)))
              (consp (cadr (car decls))) (eq (car (cadr (car decls))) 'xargs)
              (member :guard (cdr (cadr (car decls)))))
         (let ((g (cadr (member :guard (cdr (cadr (car decls)))))))
           (if (and (consp g) (eq (car g) 'and)) (cdr g) (list g))))
        (t (gc-guard-of (cdr decls)))))

(defun gc-calls (h x acc)
  ;; the argument lists of the calls of H in X (a generated symbol is an atom)
  (cond ((or (atom x) (gsym-p x)) acc)
        ((equal (car x) h) (gc-calls h (cdr x) (cons (cdr x) acc)))
        (t (gc-calls h (cdr x) (gc-calls h (car x) acc)))))

(defun gc-calls-in (h pname ds acc)
  ;; the calls of H in the defuns of its parent PNAME other than H itself
  (cond ((endp ds) acc)
        ((and (gsym-p (second (car ds))) (not (equal (second (car ds)) h))
              (has-prefix pname (cdr (second (car ds)))))
         (gc-calls-in h pname (cdr ds) (gc-calls h (cdddr (car ds)) acc)))
        (t (gc-calls-in h pname (cdr ds) acc))))

(defun gc-nths (i calls)
  (if (endp calls) nil (add-to-set-equal (nth i (car calls)) (gc-nths i (cdr calls)))))

(defun gc-position (x l i)
  (cond ((endp l) nil) ((equal x (car l)) i) (t (gc-position x (cdr l) (1+ i)))))

(defun gc-upto-p (name)
  ;; F/UPTOn
  (let ((i (search "/UPTO" name :from-end t)))
    (and i (not (search "/" name :start2 (1+ i))))))

(defun gc-conjuncts (cs d parent ds pmap cx acc)
  ;; ACC = (mismatches agree ambiguous unknown counters), the conjuncts CS of
  ;; helper defun D checked
  (if (endp cs) acc
    (let* ((c (car cs)) (h (second d)) (formals (third d))
           (v (and (consp c) (consp (cdr c)) (null (cddr c)) (second c)))
           (counter (and (gsym-p v)
                         (or (equal v (gsym "%FUEL"))
                             (and (gc-upto-p (cdr h)) (equal v (car formals))))))
           (walked (and (gsym-p v) (has-prefix "%L" (cdr v))))
           (args (and walked (gc-nths (gc-position v formals 0)
                                      (gc-calls-in h (car parent) ds nil))))
           (src (cond (counter nil)
                      (walked (and (consp args) (null (cdr args)) (gsym-p (car args)) (car args)))
                      (t v)))
           (want (and (gsym-p src) (gc-guards (gc-types-of src (cdr parent) cx) v pmap cx)))
           (acc (cond (counter
                       (if (equal c (list 'natp v))
                           (update-nth 4 (1+ (nth 4 acc)) acc)
                         (update-nth 0 (cons (list (cdr h) c :counter) (nth 0 acc)) acc)))
                      ((null want) (update-nth 3 (1+ (nth 3 acc)) acc))
                      ((not (member-equal c want))
                       (update-nth 0 (cons (list (cdr h) c :expected want) (nth 0 acc)) acc))
                      ((cdr want) (update-nth 2 (1+ (nth 2 acc)) acc))
                      (t (update-nth 1 (1+ (nth 1 acc)) acc)))))
      (gc-conjuncts (cdr cs) d parent ds pmap cx acc))))

(defun gc-helpers (hs ds pools helpers pmap cx acc)
  (cond ((endp hs) acc)
        ((and (gsym-p (second (car hs))) (member-equal (cdr (second (car hs))) helpers)
              (gc-guard-of (cdddr (car hs))))
         (let ((parent (gc-parent (cdr (second (car hs))) pools nil))
               (cs (gc-guard-of (cdddr (car hs)))))
           (gc-helpers (cdr hs) ds pools helpers pmap cx
                       (if parent
                           (gc-conjuncts cs (car hs) parent ds pmap cx acc)
                         (update-nth 0 (cons (list (cdr (second (car hs))) :no-def-or-relation) (nth 0 acc)) acc)))))
        (t (gc-helpers (cdr hs) ds pools helpers pmap cx acc))))

(defun check-helper-guards (forms events helpers pmap cx)
  ;; (mismatches agree ambiguous unknown counters); unknown: a conjunct whose
  ;; variable has no binder of its name (a formal of the parent passed on)
  (let ((ds (gc-defuns events)))
    (gc-helpers ds ds (gc-pools forms cx nil) helpers pmap cx (list nil 0 0 0 0))))

;; CASE-MATCH tests a list of n elements as n CONSPs and a final NIL; the
;; recognizers and today's shape tests say TRUE-LISTP and (LEN x) = n. This
;; rule, first in the idiom output, relates the two in its guard and
;; termination proofs (T3-shapes: without it ten functions whose callees
;; became CASE-MATCHes lose their verified guards).
(defun len-lemma ()
  (let ((x (gsym "L")) (n (gsym "N")))
    (list 'defthm (gsym "%EQUAL-LEN-CONSTANT")
          (list 'implies (list 'and (list 'syntaxp (list 'quotep n)) (list 'natp n))
                (list 'equal (list 'equal (list 'len x) n)
                      (list 'if (list 'zp n) (list 'atom x)
                            (list 'and (list 'consp x)
                                  (list 'equal (list 'len (list 'cdr x)) (list '1- n)))))))))

;; T3 L4 (idiom.lisp, "Size tests decided statically"): the %SIZE of a part
;; and of a slice of a value, for the termination proofs of the functions
;; whose run-time size test went. Only %SIZE-CAR and %SIZE-CDR are enabled.
(defun gsym-tmpl (x names)
  (cond ((and (symbolp x) (member-eq x names)) (gsym (symbol-name x)))
        ((atom x) x)
        (t (cons (gsym-tmpl (car x) names) (gsym-tmpl (cdr x) names)))))

(defun size-lemmas ()
  (gsym-tmpl
   '((defthm %size-car (implies (consp l) (< (%size (car l)) (%size l)))
       :hints (("Goal" :in-theory (enable %size))) :rule-classes :linear)
     (defthm %size-cdr (implies (consp l) (< (%size (cdr l)) (%size l)))
       :hints (("Goal" :in-theory (enable %size))) :rule-classes :linear)
     (defthm %size-take-nthcdr
       (implies (and (natp n) (<= n (len l)))
                (equal (+ (%size (take n l)) (%size (nthcdr n l))) (%size l)))
       :hints (("Goal" :in-theory (enable %size))) :rule-classes nil)
     (defthm %len-nthcdr
       (implies (and (natp k) (<= k (len l))) (equal (len (nthcdr k l)) (- (len l) k)))
       :rule-classes nil)
     (defthm %nthcdr-nthcdr
       (implies (and (natp a) (natp b)) (equal (nthcdr a (nthcdr b l)) (nthcdr (+ a b) l)))
       :rule-classes nil)
     (defthm %size-take-pos (implies (posp k) (< 0 (%size (take k l))))
       :hints (("Goal" :in-theory (enable %size) :expand ((take k l)))) :rule-classes nil)
     (defthm %size-consp-pos (implies (consp l) (< 0 (%size l)))
       :hints (("Goal" :in-theory (enable %size))) :rule-classes nil)
     (defthm %true-listp-nthcdr (implies (true-listp l) (true-listp (nthcdr n l)))
       :rule-classes nil)
     (defthmd %size-split-1
       (implies (and (natp k) (natp j) (<= k j) (< j (len l)) (case-split (< 0 k)))
                (< (%size (take (+ 1 (- k) j) (nthcdr k l))) (%size l)))
       :hints (("Goal" :in-theory (disable take nthcdr len)
                :use ((:instance %size-take-nthcdr (n k))
                      (:instance %size-take-nthcdr (n (- (+ 1 j) k)) (l (nthcdr k l)))
                      %len-nthcdr %size-take-pos
                      (:instance %nthcdr-nthcdr (a (- (+ 1 j) k)) (b k)))))
       :rule-classes :linear)
     (defthmd %size-split-0
       (implies (and (natp j) (< j (len l)) (true-listp l) (nthcdr (+ 1 j) l))
                (< (%size (take (+ 1 j) l)) (%size l)))
       :hints (("Goal" :in-theory (disable take nthcdr len)
                :use ((:instance %size-take-nthcdr (n (+ 1 j)))
                      (:instance %size-consp-pos (l (nthcdr (+ 1 j) l)))
                      (:instance %true-listp-nthcdr (n (+ 1 j))))))
       :rule-classes :linear)
     (defthmd %take-0 (equal (take 0 l) nil))
     (defthmd %nthcdr-0 (equal (nthcdr 0 l) l)))
   '(l k j n a b %size %size-car %size-cdr %size-take-nthcdr %len-nthcdr %nthcdr-nthcdr
       %size-take-pos %size-consp-pos %true-listp-nthcdr %size-split-1 %size-split-0
       %take-0 %nthcdr-0)))

(defun with-len-lemma (parts)
  (if (endp parts) parts
    (cons (cons (car (car parts)) (cons (len-lemma) (append (size-lemmas) (cdr (car parts)))))
          (cdr parts))))

;; --- Derived checks (T3 L2, notes/T3-derived-check.md) ----------------------
;;
;; A relation in the mode :multi has two variants: the check R(inputs,
;; output) and the output variant R/SPLIT(inputs), each with a function per
;; rule. The idiom config's (:derived-check "Rel" :reason ...) says that Rel
;; is a function of its inputs: R/SPLIT gives the result of the first rule
;; that applies, and R holds of that result only. The check variant's rule
;; functions and helpers (R/R-x, R/MATCHk, ...) then go, and R is
;;   (defun R (in ... out) (equal (R/SPLIT in ...) (list out)))
;; placed after R/SPLIT. It is refused (fty-idiom fails) unless every rule
;; function R/R-x has its twin R/SPLIT/R-x (the output variant drops no
;; rule), nothing that stays calls a function that goes, and nothing calls R
;; before its new place.

(defun dc-entries (icfg)
  ;; the relation ids of the (:derived-check "Rel" ...) entries
  (cond ((atom icfg) nil)
        ((and (consp (car icfg)) (eq (car (car icfg)) :derived-check)
              (consp (cdr (car icfg))) (stringp (second (car icfg))))
         (cons (second (car icfg)) (dc-entries (cdr icfg))))
        (t (dc-entries (cdr icfg)))))

(defun dc-goes-p (name n)
  ;; NAME is the check variant N or one of its functions, not N/SPLIT's
  (let ((s (concatenate 'string n "/SPLIT")))
    (or (equal name n)
        (and (has-prefix (concatenate 'string n "/") name)
             (not (equal name s))
             (not (has-prefix (concatenate 'string s "/") name))))))

(defun dc-gone (names n)
  (cond ((endp names) nil)
        ((dc-goes-p (car names) n) (cons (car names) (dc-gone (cdr names) n)))
        (t (dc-gone (cdr names) n))))

(defun dc-missing-twins (gone n names)
  ;; the rule functions N/R-x among GONE without N/SPLIT/R-x in NAMES
  (let ((r (concatenate 'string n "/R-")))
    (cond ((endp gone) nil)
          ((and (has-prefix r (car gone))
                (not (member-equal (concatenate 'string n "/SPLIT/R-"
                                                (subseq (car gone) (length r) (length (car gone))))
                                   names)))
           (cons (car gone) (dc-missing-twins (cdr gone) n names)))
          (t (dc-missing-twins (cdr gone) n names)))))

(defun dc-kept-defuns (ds n)
  (cond ((atom ds) nil)
        ((and (consp (car ds)) (eq (car (car ds)) 'defun) (gsym-p (cadr (car ds)))
              (dc-goes-p (cdr (cadr (car ds))) n))
         (dc-kept-defuns (cdr ds) n))
        (t (cons (car ds) (dc-kept-defuns (cdr ds) n)))))

(defun dc-events (evs n new)
  ;; EVS without the check variant's defuns, NEW after the event of N/SPLIT
  (if (atom evs) nil
    (let* ((ev (car evs)) (names (ev-defun-names ev))
           (kept (cond ((null names) (list ev))
                       ((eq (car ev) 'defun) (if (dc-goes-p (car names) n) nil (list ev)))
                       (t (let ((k (dc-kept-defuns (cdr ev) n)))
                            (cond ((endp k) nil)
                                  ((endp (cdr k)) (list (car k)))
                                  (t (list (cons 'mutual-recursion k)))))))))
      (append kept
              (if (member-equal (concatenate 'string n "/SPLIT") names) (list new) nil)
              (dc-events (cdr evs) n new)))))

(defun dc-parts (parts n new)
  (if (atom parts) nil
    (cons (cons (car (car parts)) (dc-events (cdr (car parts)) n new))
          (dc-parts (cdr parts) n new))))

(defun dc-defun (name ds)
  (cond ((endp ds) nil)
        ((equal (second (car ds)) (gsym name)) (car ds))
        (t (dc-defun name (cdr ds)))))

(defun dc-used-before (n evs)
  ;; the names of the first event that mentions N before N is defined
  (cond ((endp evs) nil)
        ((member-equal n (ev-defun-names (car evs))) nil)
        ((gsym-occurs (gsym n) (car evs)) (or (ev-defun-names (car evs)) (list (car evs))))
        (t (dc-used-before n (cdr evs)))))

(defun derive-check (parts id cx)
  ;; (mv err parts gone): GONE, the names of the functions taken out
  (let* ((n (tbl-name :rel id cx))
         (ds (gc-defuns (part-events parts)))
         (d (and n (dc-defun n ds)))
         (s (and n (dc-defun (concatenate 'string n "/SPLIT") ds))))
    (cond ((or (null d) (null s))
           (mv (msg "derived check ~x0: no check variant and output variant" id) parts nil))
          ((not (equal (len (third d)) (1+ (len (third s)))))
           (mv (msg "derived check ~x0: the output variant does not take the check's inputs" id) parts nil))
          (t (let* ((names (all-defun-names (part-events parts)))
                    (gone (remove-equal n (dc-gone names n)))
                    (missing (dc-missing-twins gone n names))
                    (formals (third d))
                    (new (mk-defun (second d) formals
                                   (list 'equal (cons (second s) (butlast formals 1))
                                         (list 'list (car (last formals))))))
                    (new-parts (dc-parts parts n new))
                    (evs (part-events new-parts))
                    (left (intersection-equal gone (collect-gsyms evs nil)))
                    (early (dc-used-before n evs)))
               (cond (missing (mv (msg "derived check ~x0: rules the output variant drops: ~x1" id missing) parts nil))
                     (left (mv (msg "derived check ~x0: functions of the check variant still called: ~x1" id left) parts nil))
                     (early (mv (msg "derived check ~x0: called before the output variant, in ~x1" id early) parts nil))
                     (t (mv nil new-parts gone))))))))

(defun derive-checks (parts ids cx)
  ;; (mv err parts report): REPORT, (id . number of functions taken out) each
  (if (endp ids) (mv nil parts nil)
    (mv-let (err parts gone) (derive-check parts (car ids) cx)
      (if err (mv err parts nil)
        (mv-let (err parts report) (derive-checks parts (cdr ids) cx)
          (mv err parts (acons (car ids) (len gone) report)))))))

(defun fty-idiom-2 (target frags vars icfg state)
  (mv-let (dc-err dc-parts dc-report)
    (derive-checks (cadr (member :parts (@ il2acl2-gen))) (dc-entries icfg)
                   (third (cadr (member :prep (@ il2acl2-gen)))))
  (if dc-err (mv dc-err state)
  (let* ((g (@ il2acl2-gen))
         (parts dc-parts)
         (builtins (cadr (member :builtins g)))
         (prep (cadr (member :prep g)))
         (rt-names (cadr (member :rt-names g)))
         (main-clash (clashing-exports (idiom-imports)
                                       (collect-gsyms (part-events parts) (strip-cars builtins))))
         (imports (set-difference-eq (idiom-imports) main-clash))
         (cx (third prep))
         (cx (acons :fty-import-names (symbol-name-lst imports) cx))
         (cx (acons :witness-pkg (tgt :witness-pkg target)
                    (acons :fty-fragments frags
                           (acons :fty-vars (vars-alist vars nil)
                                  (acons :idiom-config icfg
                                         (acons :fty-want-lists
                                                (fn-types-list-ids (cadr (member :fn-types g)) nil)
                                                cx))))))
         (cx (cx-put :fty-vars (fty-alias-vars (strip-cars (cx-get :typ-defs cx))
                                               (cx-get :fty-vars cx) cx)
                     cx)))
    (mv-let (units errs cx state) (fty-units (typ-units (first prep)) cx state)
      (let ((errs (append errs (reverse (cx-get :errs cx)))))
        (if errs (mv (msg "il2acl2 FTY types: ~x0" errs) state)
          (let* ((fnames (append (strip-cdrs (function-names (cx-get :tbl cx))) (cx-get :rt-names cx)))
                 (pmap (pred-map (all-unit-events units) nil))
                 (units (add-inversions units pmap (ev-tags (all-unit-events units) nil)))
                 (n-inv (count-make-events units))
                 (kinds (reverse (cx-get :fty-kinds cx)))
                 (allevs (all-unit-events units))
                 (names (fty-names allevs fnames (cons nil nil)))
                 (bases (fty-type-names allevs))
                 (excl (excluded-imports imports names bases))
                 (lost (intersection-eq excl *fty-kept-imports*))
                 (recs (recs-of-kinds kinds '(:sum :prod :rec) cx))
                 (units (fsyms-to-gsyms units))
                 (n-access (count-rec-access parts))
                 (parts (resolve-rec-access parts kinds cx))
                 (n-left (count-get-field parts))
                 (old-names (all-defun-names (part-events parts)))
                 (dropped (dropped-of old-names recs)))
            (mv-let (anchored aerrs) (anchor-units units (def-sites parts 0 nil) cx)
              (mv-let (new-parts n-guarded)
                (guarded-parts (splice-parts parts 0 recs anchored) (cadr (member :fn-types g)) pmap cx 0)
              (mv-let (new-parts shared) (share-helpers (tidy-parts new-parts))
              (let* (
                     (new-parts (with-len-lemma new-parts))
                     (new-events (part-events new-parts))
                     (left (intersection-equal (helpers-only dropped) (collect-gsyms new-events nil)))
                     (twice (intersection-equal (car names) (all-defun-names new-events)))
                     (gchk (check-helper-guards (first prep) new-events (cadr (member :helper-fns g)) pmap cx))
                     (clash (union-eq excl (clashing-exports (idiom-imports)
                                                             (collect-gsyms new-events (strip-cars builtins))))))
                (cond (lost (mv (msg "il2acl2 FTY types take standard names: ~x0" lost) state))
                      (aerrs (mv (msg "il2acl2 FTY types without a place: ~x0" aerrs) state))
                      (left (mv (msg "il2acl2 FTY: dropped helpers still called: ~x0" left) state))
                      (twice (mv (msg "il2acl2 FTY: names both the types and the generated code define: ~x0" twice) state))
                      ((car gchk) (mv (msg "il2acl2 FTY: helper guards that are not the types of the IL binders: ~x0" (car gchk)) state))
                      (t
                       (let ((state (f-put-global 'il2acl2-gen
                                                  (list* :parts new-parts :events new-events
                                                         :fty-kinds kinds
                                                         :derived-checks dc-report :shared-helpers shared g)
                                                  state)))
                         (prog2$
                          (progn$
                          (cw "~%il2acl2 FTY: derived checks (relation . functions taken out): ~x0~%" dc-report)
                          (cw "~%il2acl2 FTY: ~x0 helpers shared with an earlier one of the same body~%" (len shared))
                          (cw "~%il2acl2 FTY: ~x0 record reads by FTY accessor, ~x1 left as %GET-FIELD~%" n-access n-left)
                          (cw "~%il2acl2 FTY: ~x0 inversion lemmas; ~x1 functions with a :guard from their signature or formals (~x2 helpers recorded)~%" n-inv n-guarded (len (cadr (member :helper-fns g))))
                          (cw "~%il2acl2 FTY: helper guards against the IL binders: ~x0 conjuncts agree, ~x1 counters, ~x2 ambiguous (the name has several types in its def or relation), ~x3 not checked; no mismatch~%"
                              (nth 1 gchk) (nth 4 gchk) (nth 2 gchk) (nth 3 gchk))
                          (cw "~%il2acl2 FTY: ~x0 types: ~x1 sums, ~x2 products, ~x3 records, ~x4 aliases, ~x5 leaves, ~x6 parameterized (no FTY type); ~x7 events in ~x8 units; ~x9 generated recognizers and helpers replaced~%"
                              (len kinds) (count-kind :sum kinds) (count-kind :prod kinds)
                              (count-kind :rec kinds) (count-kind :alias kinds)
                              (count-kind :leaf kinds) (count-kind :params kinds) (len allevs)
                              (len anchored) (len dropped)))
                          (write-idiom-package target clash rt-names state)))))))))))))))))

(defun fty-idiom (target state)
  (mv-let (erp frags state) (read-list-file (tgt :fragments target) state)
    (if erp (mv erp state)
      (mv-let (erp vars state) (read-list-file (tgt :vars target) state)
        (if erp (mv erp state)
          (mv-let (erp icfg state) (read-list-file (tgt :idiom-config target) state)
            (if erp (mv erp state)
              (mv-let (erp state) (wit-init target state)
                (if erp (mv erp state)
                  (mv-let (erp state) (fty-idiom-2 target frags vars icfg state)
                    (if erp (mv erp state)
                      (let ((state (wit-write target state))) (mv nil state)))))))))))))
