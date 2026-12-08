; Prototype (plan/wasm3-translation-refactor T1): FTY types with :layout :list
; for the syntax definitions of the IL, a sketch of what il2acl2 could emit.
;
; For a recursive group (instr), one FTY::DEFTYPES: a DEFTAGSUM per variant
; and a DEFLIST per list of a member. A case's fields are typed when their IL
; type is a type name, or a list or option of one; any other field (a type
; with arguments, such as num_(numtype)) is left untyped and checked, with
; the case's premises, by a :REQUIRE that the translator's own compiler
; (CREC, CPREMS) writes. A case with a :REQUIRE gets one witness, a value of
; the case found here by running the generated recognizer, and every field's
; :REQFIX falls back to the witness's field.
;
; The types the group refers to are wrapped as FTY fixtypes around their
; generated recognizers (LEAF), with a witness found the same way.
;
; Symbols: names this prototype defines are in package W3F (written to
; package.lsp, ACL2's exports minus the names defined here); generated
; functions keep their W3T names.
(in-package "IL2ACL2")
(include-book "../../../il2acl2/emit")
(program)
(set-state-ok t)

(defun fsym (name) (cons :%fty-sym name))          ; a W3F name
(defun ftysym (name) (intern$ name "FTY")) ; FTY's macros, at run time
(defun fsym-p (x) (and (consp x) (eq (car x) :%fty-sym)))

; --- Setup: the forms and compilation context of phase 1 -----------------

(defun fty-setup (target state)
  ;; (mv erp forms cx state)
  (mv-let (rt-files rt-book state) (rt-files-for (tgt :version target) state)
    (declare (ignore rt-book))
    (mv-let (erp rt-names state) (rt-defined-names rt-files nil state)
      (if erp (mv erp nil nil state)
        (mv-let (erp forms hints state) (read-il (tgt :il target) state)
          (if erp (mv erp nil nil state)
            (mv-let (erp cfg state) (read-il-file (tgt :config target) state)
              (if erp (mv erp nil nil state)
                (let ((prep (phase1-prep forms hints (car cfg) rt-names)))
                  (mv nil (first prep) (third prep) state))))))))))

(defun typ-form (id cx) (cdr (assoc-equal id (cx-get :typ-defs cx))))

; The ACL2 name of a type without the -P: "instr" -> "INSTR".
(defun typ-base (id cx)
  (let ((p (tbl-name :typ id cx)))
    (subseq p 0 (- (length p) 2))))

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

(defun w3t-sym (name) (intern$ name "W3T"))

(defun filter-accepted (pred vals state)
  (if (endp vals) (mv nil state)
    (mv-let (erp r state)
      (trans-eval (list pred (list 'quote (car vals))) 'gen-fty state t)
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
                    (filter-accepted (w3t-sym (tbl-name :typ id cx)) vs state))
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
      (trans-eval (list* pred (list 'quote (car vals)) args) 'gen-fty state t)
      (if (and (not erp) (cdr r))
          (mv t (car vals) state)
        (first-accepted pred args (cdr vals) state)))))



; --- Field types ---------------------------------------------------------

(defun var-noargs-p (ty cx)
  (and (is ty "VAR") (true-listp ty) (= (len ty) 2) (stringp (second ty))
       (not (member-equal (second ty) (cx-get :tparams cx)))))

; The FTY type of a field: (:typ id) (:list id) (:opt id) (:list-opt id),
; or nil for a field left untyped and checked by :REQUIRE.
(defun fmap (ty grp cx)
  (cond ((var-noargs-p ty cx) (list :typ (second ty)))
        ((and (nodep ty "ITER" 2) (var-noargs-p (second ty) cx))
         (cond ((atom-is (third ty) "LIST") (list :list (second (second ty))))
               ((and (atom-is (third ty) "OPT") (not (member-equal (second (second ty)) grp)))
                (list :opt (second (second ty))))
               (t nil)))
        ((and (nodep ty "ITER" 2) (atom-is (third ty) "OPT")
              (nodep (second ty) "ITER" 2) (atom-is (third (second ty)) "LIST")
              (var-noargs-p (second (second ty)) cx)
              (not (member-equal (second (second (second ty))) grp)))
         (list :list-opt (second (second (second ty)))))
        (t nil)))

(defun spec-name (spec cx)
  (let ((b (typ-base (second spec) cx)))
    (case (car spec)
      (:typ b)
      (:list (concatenate 'string b "-LIST"))
      (:opt (concatenate 'string b "-OPT"))
      (t (concatenate 'string b "-LIST-OPT")))))

; A field name for a component bound to "_".
(defun anon-base (ty)
  (cond ((and (is ty "VAR") (stringp (second ty))) (second ty))
        ((nodep ty "ITER" 2)
         (concatenate 'string (anon-base (second ty))
                      (cond ((atom-is (third ty) "OPT") "?") (t "*"))))
        (t "field")))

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

(defun case-fields (bs grp used cx)
  (if (endp bs) nil
    (let* ((name (second (car bs))) (ty (third (car bs)))
           (base (if (equal name "_") (base-name (anon-base ty) nil) (cdr (var-sym name cx))))
           (u (uniq-name base used 1)))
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

; (mv product specs errs cx state) for one case of the group's variant.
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

(defun fty-case (c pred grp cx state)
  (fty-case-form c :tagged pred grp cx state))

(defun fty-cases (cs pred grp cx state)
  (if (endp cs) (mv nil nil nil cx state)
    (mv-let (p specs errs cx state) (fty-case (car cs) pred grp cx state)
      (mv-let (ps specs2 errs2 cx state) (fty-cases (cdr cs) pred grp cx state)
        (mv (if p (cons p ps) ps) (append specs specs2) (append errs errs2) cx state)))))

; --- Leaves: generated recognizers as fixtypes ----------------------------

(defun leaf-specs (specs grp)
  ;; the field types outside the group, with the element types they need
  (cond ((endp specs) nil)
        ((or (null (car specs)) (member-equal (second (car specs)) grp))
         (leaf-specs (cdr specs) grp))
        (t (append (case (car (car specs))
                     (:typ (list (car specs)))
                     (:list-opt (list (list :typ (second (car specs)))
                                      (list :list (second (car specs)))
                                      (car specs)))
                     (t (list (list :typ (second (car specs))) (car specs))))
                   (leaf-specs (cdr specs) grp)))))

(defun specs-of-kind (k specs)
  (cond ((endp specs) nil)
        ((eq (car (car specs)) k) (cons (car specs) (specs-of-kind k (cdr specs))))
        (t (specs-of-kind k (cdr specs)))))

(defun wrapper-pred-event (name gen-pred)
  ;; NAME-P: the generated recognizer, with guard T
  (let ((x (fsym "X")))
    (list 'defun (fsym (concatenate 'string name "-P")) (list x)
          (list 'declare (list 'xargs :guard t))
          (list 'ec-call (list gen-pred x)))))

(defun fixtype-events (name pred wit)
  ;; NAME-FIX, its two theorems and DEFFIXTYPE NAME
  (let ((fix (fsym (concatenate 'string name "-FIX")))
        (x (fsym "X")))
    (list (list 'defun fix (list x) (list 'declare (list 'xargs :guard t))
                (list 'if (list pred x) x (list 'quote wit)))
          (list 'defthm (fsym (concatenate 'string name "-P-OF-" name "-FIX"))
                (list pred (list fix x)))
          (list 'defthm (fsym (concatenate 'string name "-FIX-WHEN-" name "-P"))
                (list 'implies (list pred x) (list 'equal (list fix x) x)))
          (list (ftysym "DEFFIXTYPE") (fsym name) :pred pred :fix fix
                :equiv (fsym (concatenate 'string name "-EQUIV")) :define t))))

(defun leaf-typ-events (specs cx state)
  ;; (mv events errs state)
  (if (endp specs) (mv nil nil state)
    (let* ((id (second (car specs)))
           (pred (w3t-sym (tbl-name :typ id cx))))
      (mv-let (vs memo state) (cands-typ id 5 nil cx state)
       (declare (ignore memo))
      (mv-let (found wit state)
        (first-accepted pred nil vs state)
        (mv-let (evs errs state) (leaf-typ-events (cdr specs) cx state)
          (if found
              (let ((name (typ-base id cx)))
                (mv (append (list (wrapper-pred-event name pred)
                                  (list 'in-theory (list 'disable (fsym (concatenate 'string name "-P")))))
                            (fixtype-events name (fsym (concatenate 'string name "-P")) wit)
                            evs)
                    errs state))
            (mv evs (cons (list :no-leaf-witness id) errs) state))))))))

(defun leaf-list-events (specs cx)
  (if (endp specs) nil
    (cons (list (ftysym "DEFLIST") (fsym (spec-name (car specs) cx))
                :elt-type (fsym (typ-base (second (car specs)) cx)) :true-listp t)
          (leaf-list-events (cdr specs) cx))))

(defun leaf-opt-events (specs cx)
  ;; an option x? is nil or (v)
  (if (endp specs) nil
    (let* ((name (spec-name (car specs) cx))
           (elt (fsym (concatenate 'string (typ-base (second (car specs)) cx)
                                   (if (eq (car (car specs)) :opt) "-P" "-LIST-P"))))
           (pred (fsym (concatenate 'string name "-P")))
           (x (fsym "X")))
      (append (list (list 'defun pred (list x) (list 'declare (list 'xargs :guard t))
                          (list 'or (list 'null x)
                                (list 'and (list 'consp x) (list 'null (list 'cdr x))
                                      (list elt (list 'car x))))))
              (fixtype-events name pred nil)
              (leaf-opt-events (cdr specs) cx)))))

; --- The group ---------------------------------------------------------

; The cases of a one-instance variant type.
(defun variant-cases (id cx)
  (let* ((x (typ-form id cx)) (inst (car (last x))) (dt (car (last inst))))
    (and (is dt "VARIANT") (cdr dt))))

(defun remove-if-not-inst (xs)
  (cond ((endp xs) nil)
        ((is (car xs) "INST") (cons (car xs) (remove-if-not-inst (cdr xs))))
        (t (remove-if-not-inst (cdr xs)))))

(defun typ-deftyp (id cx)
  ;; the deftyp of a one-instance type, or nil
  (let* ((x (typ-form id cx)) (insts (remove-if-not-inst (cddr x))))
    (and (consp insts) (null (cdr insts)) (car (last (car insts))))))

; --- Records: (:%REC (:F1 . v1) ... (:Fn . vn)), fields in order -------

(defun cdr-n (i y) (if (zp i) y (list 'cdr (cdr-n (1- i) y))))

(defun rec-fields (fs grp cx)
  ;; IL (field ATOM ty) -> (sym spec "_" ty)
  (if (endp fs) nil
    (let* ((f (car fs)) (ty (third f)))
      (cons (list (gsym (string-upcase (second f))) (fmap ty grp cx) "_" ty)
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
                  (list :acc-body (list 'cdr (list 'car (cdr-n i (fsym "X"))))))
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
         (x (fsym "X")) (name (typ-base id cx)))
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
                (mv (list (ftysym "DEFFLEXSUM") (fsym name)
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

; (mv deftypes leaf-events errs cx state) for the group GRP, a list of type
; ids each with one instance, with the first K cases of each variant. A
; variant with tags becomes a deftagsum; one atom-free case with several
; fields, a defprod (:layout :list, no tag); a record, a defflexsum.
(defun fty-group-1 (ids k grp cx state)
  (if (endp ids) (mv nil nil nil cx state)
    (let* ((id (car ids))
           (pred (w3t-sym (tbl-name :typ id cx)))
           (dt (typ-deftyp id cx))
           (cs (and (is dt "VARIANT") (take-n k (cdr dt)))))
      (mv-let (ev specs errs cx state)
        (cond ((is dt "STRUCT") (fty-rec id (cdr dt) pred grp cx state))
              ((and (consp cs) (atom-free-p (second (car cs))))
               (if (or (consp (cdr cs)) (< (len (case-binds (car cs))) 2))
                   (mv nil nil (list (list :newtype-or-mixed id)) cx state)
                 (mv-let (p specs errs cx state) (fty-case-form (car cs) :bare pred grp cx state)
                   (mv (and p (list* (ftysym "DEFPROD") (fsym (typ-base id cx)) (second p)
                                     :layout :list (cddr p)))
                       specs errs cx state))))
              ((consp cs)
               (mv-let (ps specs errs cx state) (fty-cases cs pred grp cx state)
                 (mv (list* (ftysym "DEFTAGSUM") (fsym (typ-base id cx)) :layout :list ps)
                     specs errs cx state)))
              (t (mv nil nil (list (list :form-not-mapped id)) cx state)))
        (mv-let (sums specs2 errs2 cx state) (fty-group-1 (cdr ids) k grp cx state)
          (mv (if ev (cons ev sums) sums)
              (append specs specs2) (append errs errs2) cx state))))))

(defun group-lists (specs grp cx)
  ;; the lists of group members the cases use, once each
  (cond ((endp specs) nil)
        ((and (eq (car (car specs)) :list) (member-equal (second (car specs)) grp))
         (cons (list (ftysym "DEFLIST") (fsym (spec-name (car specs) cx))
                     :elt-type (fsym (typ-base (second (car specs)) cx)) :true-listp t)
               (group-lists (remove-equal (car specs) (cdr specs)) grp cx)))
        (t (group-lists (cdr specs) grp cx))))

; --- Ordering: deftypes only for a cycle --------------------------------
;
; With list(X) untyped (its recognizer ignores X), a recursive group of the
; IL may have no cycle among its FTY types. Then each type is its own event,
; in an order where a type comes after the types its fields name.

(defun ev-name (ev) (cdr (second ev)))          ; the fsym's string

(defun fsyms-in (x acc)
  ;; the W3F names X mentions, except a product's own :TYPE-NAME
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

(defun dt-events (dt)
  (if (eq (car dt) :events) (cdr dt) (list dt)))

(defun fty-group (ids k cx state)
  ;; (mv leaf-events deftypes-event aux-events errs state)
  (let* ((cx (cx-put :fn (concatenate 'string (typ-base (car ids) cx) "-FTY") cx))
         (cx (cx-put :aux nil (cx-put :n 0 (cx-put :tparams nil cx)))))
    (mv-let (sums specs errs cx state) (fty-group-1 ids k ids cx state)
      (let* ((leaves (remove-duplicates-equal (leaf-specs specs ids)))
             (lists (group-lists specs ids cx)))
        (mv-let (tevs lerrs state) (leaf-typ-events (specs-of-kind :typ leaves) cx state)
          (mv (append tevs
                      (leaf-list-events (specs-of-kind :list leaves) cx)
                      (leaf-opt-events (append (specs-of-kind :opt leaves)
                                               (specs-of-kind :list-opt leaves)) cx))
              (let ((evs (append sums lists)))
                (mv-let (ordered ok) (topo-evs evs nil (strip-cdrs (acl2::strip-cadrs evs)) (len evs))
                  (if ok (cons :events ordered)
                    (list* (ftysym "DEFTYPES") (fsym (concatenate 'string (typ-base (car ids) cx) "-TYPES"))
                           evs))))
              (reverse (cx-get :aux cx))
              (append errs lerrs (cx-get :errs cx))
              state))))))

; --- Symbols -----------------------------------------------------------

(defun fty-names (x fnames acc)
  ;; every W3F name: fsyms, and translator symbols that are not functions
  (cond ((fsym-p x) (if (member-equal (cdr x) acc) acc (cons (cdr x) acc)))
        ((gsym-p x) (if (or (member-equal (cdr x) fnames) (member-equal (cdr x) acc)) acc
                      (cons (cdr x) acc)))
        ((consp x) (fty-names (cdr x) fnames (fty-names (car x) fnames acc)))
        (t acc)))

(defun fty-convert (x fnames)
  (cond ((fsym-p x) (intern$ (cdr x) "W3F"))
        ((gsym-p x) (intern$ (cdr x) (if (member-equal (cdr x) fnames) "W3T" "W3F")))
        ((consp x) (cons (fty-convert (car x) fnames) (fty-convert (cdr x) fnames)))
        (t x)))

(defun prefix-of-any (s bases)
  (and (consp bases)
       (or (let ((b (concatenate 'string (car bases) "-")))
             (and (<= (length b) (length s)) (equal (subseq s 0 (length b)) b)))
           (prefix-of-any s (cdr bases)))))

(defun excluded-exports (exports names bases)
  ;; ACL2 exports whose name the prototype defines, or one FTY may derive
  ;; from a type name (NAME-P, NAME-FIX, ...)
  (cond ((endp exports) nil)
        ((let ((s (symbol-name (car exports))))
           (or (member-equal s names) (member-equal s bases) (prefix-of-any s bases)))
         (cons (car exports) (excluded-exports (cdr exports) names bases)))
        (t (excluded-exports (cdr exports) names bases))))

(defun fty-type-names (evs)
  ;; the names of the FTY types and fixtypes defined by EVS
  (cond ((atom evs) nil)
        ((and (consp (car evs))
              (symbolp (car (car evs)))
              (member-equal (symbol-name (car (car evs))) '("DEFTAGSUM" "DEFFLEXSUM" "DEFPROD" "DEFLIST" "DEFFIXTYPE")))
         (cons (cdr (second (car evs))) (fty-type-names (cdr evs))))
        ((and (consp (car evs)) (eq (car (car evs)) (ftysym "DEFTYPES")))
         (append (fty-type-names (cddr (car evs))) (fty-type-names (cdr evs))))
        (t (fty-type-names (cdr evs)))))

(defun dup-names (l)
  (cond ((endp l) nil)
        ((member-equal (car l) (cdr l)) (cons (car l) (dup-names (cdr l))))
        (t (dup-names (cdr l)))))

(defun concat-all (ls) (if (endp ls) nil (append (car ls) (concat-all (cdr ls)))))

;; --- Split: the cases of a group's first sum, in families (T1 option 2) ---
;;
;; FTY's deftranssum refuses recursive members, so the join is a defflexsum.
;; The recursive cases stay direct products of the sum. The others, in IL
;; order, go into families of at most G cases: each a deftagsum defined
;; before the group, joined as a product whose value is the family's own
;; value (same data). Lemmas tell FTY which tags each family has.

(defun apply-concat (l) (if (endp l) "" (concatenate 'string (car l) (apply-concat (cdr l)))))
(defmacro fs (&rest parts) (list 'fsym (list 'apply-concat (cons 'list parts))))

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

(defun chunks (l g)
  (if (endp l) nil
    (cons (take-n g l) (chunks (nthcdr g l) g))))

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
    (append (list sym) ty (list :acc-body (list 'car (cdr-n i (fsym "X")))) rest)))

(defun fields-flex (fs i)
  (if (endp fs) nil (cons (field-flex (car fs) i) (fields-flex (cdr fs) (1+ i)))))

(defun direct-prod (p sum)
  ;; a deftagsum :layout :list product, as a defflexsum product
  (let* ((tag (first p)) (fields (second p)) (x (fsym "X")))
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
  (let ((x (fsym "X")) (v (fsym "VAL")))
    (append (list (intern$ kind "KEYWORD"))
            (and (not lastp)
                 (list :cond (list 'and (list 'consp x)
                                   (list 'equal (list (fs sum "-FAMILY") (list 'car x)) j))))
            (list :fields (list (list v :type (fsym fam) :acc-body x))
                  :ctor-body v
                  :type-name (fs fam "-WRAP")))))

(defun family-names (sum n i)
  (if (zp n) nil
    (cons (concatenate 'string sum "-F" (nat-str i)) (family-names sum (1- n) (1+ i)))))

(defun named-prods (ps sum)
  ;; keep the one-sum version's names: SUM-TAG, SUM-TAG->FIELD
  (if (endp ps) nil
    (cons (append (car ps) (list :base-name (fs sum "-" (symbol-name (car (car ps))))))
          (named-prods (cdr ps) sum))))

(defun families-events (sum fams chunks j)
  (if (endp fams) nil
    (let ((tags (strip-cars (car chunks))))
      (append (list (list* (ftysym "DEFTAGSUM") (fsym (car fams)) :layout :list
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

(defun fty-split (dt g)
  ;; DT: (DEFTYPES name (DEFTAGSUM sum :layout :list . ps) . lists) from fty-group.
  ;; G: a family size, or the families as a list of (name tag-name ...)
  ;; covering every non-recursive case. Returns the events of the split
  ;; version, or (:error msg).
  (let* ((sumev (third dt)) (sum (cdr (second sumev))) (ps (nthcdr 4 sumev))
         (lists (cdddr dt))
         (rec-names (cons sum (strip-cdrs (acl2::strip-cadrs lists)))))
    (mv-let (rec others) (split-prods ps rec-names)
      (let* ((cks (if (natp g) (chunks others g) (named-chunks g others)))
             (fams (if (natp g) (family-names sum (len cks) 1)
                     (prefix-names (concatenate 'string sum "-") (strip-cars g))))
             (kinds (if (natp g) fams (strip-cars g))))
        (if (or (set-difference-equal (strip-cars others) (strip-cars (concat-all cks)))
                (dup-names (strip-cars (concat-all cks))))
            (list :error (list :families-cover (len (concat-all cks)) :of (len others)
                               :uncovered (set-difference-equal (strip-cars others) (strip-cars (concat-all cks)))
                               :in-two (dup-names (strip-cars (concat-all cks)))))
        (append (family-fn-events sum cks)
                (families-events sum fams cks 1)
                (list (list* (ftysym "DEFTYPES") (second dt)
                             (list* (ftysym "DEFFLEXSUM") (fsym sum)
                                    :post-pred-events (member-lemmas sum fams)
                                    (append (direct-prods rec sum) (family-prods sum fams kinds 1)))
                             lists))
                (user-lemmas sum fams kinds)))))))

(defun fty-runs (ids ks cx state)
  ;; (mv runs errs state), a run (k leaf-events deftypes aux)
  (if (endp ks) (mv nil nil state)
    (mv-let (leaves dt aux errs state) (fty-group ids (car ks) cx state)
      (mv-let (runs errs2 state) (fty-runs ids (cdr ks) cx state)
        (mv (cons (list (car ks) leaves dt aux) runs) (append errs errs2) state)))))

; Phase 1 (package IL2ACL2): compute, store in state global FTY-GEN, write
; OUTDIR/package.lsp. IDS: the group; KS: the numbers of cases per run;
; GS: family sizes for split versions of the largest run.
;; --- Families from the spec's fragments ------------------------------
;;
;; FRAGS (fragments-<v>.lsp, from spec-fragments.sh): (type fragment file
;; (head ...)) per syntax declaration with cases; an uppercase head is a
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

(defun resolve-gs (gs ty cx state)
  ;; replace each (:fragments FILE TABLE) in GS by its resolved families
  (if (endp gs) (mv nil nil state)
    (mv-let (rest errs state) (resolve-gs (cdr gs) ty cx state)
      (if (and (consp (car gs)) (eq (car (car gs)) :fragments))
          (mv-let (erp objs state) (read-il-file (second (car gs)) state)
            (if erp (mv rest (cons (list :fragments-file erp) errs) state)
              (mv-let (fams errs2) (resolve-families (third (car gs)) ty (car objs)
                                                     (variant-cases ty cx))
                (mv (cons fams rest) (append errs2 errs) state))))
        (mv (cons (car gs) rest) errs state)))))

(defun split-errors (splits)
  (cond ((endp splits) nil)
        ((eq (car (cdr (car splits))) :error)
         (cons (cons (car (car splits)) (cdr (cdr (car splits)))) (split-errors (cdr splits))))
        (t (split-errors (cdr splits)))))

(defun w3t-preds (ids cx)
  ;; (base-name . W3T recognizer) per type of the group
  (if (endp ids) nil
    (acons (typ-base (car ids) cx) (w3t-sym (tbl-name :typ (car ids) cx))
           (w3t-preds (cdr ids) cx))))

(defun fty-splits (dt gs)
  (if (endp gs) nil (cons (cons (car gs) (fty-split dt (car gs))) (fty-splits dt (cdr gs)))))

(defun fty-phase1 (target ids ks gs outdir state)
  (mv-let (erp forms cx state) (fty-setup target state)
    (declare (ignore forms))
    (if erp (mv erp state)
      (mv-let (runs errs state) (fty-runs ids ks cx state)
       (mv-let (gs gerrs state) (resolve-gs gs (car ids) cx state)
        (if (or errs gerrs) (mv (msg "gen-fty: ~x0" (append errs gerrs)) state)
          (let* ((fnames (append (strip-cdrs (function-names (cx-get :tbl cx))) (cx-get :rt-names cx)))
                 (splits (fty-splits (third (car (last runs))) gs))
                 (serrs (split-errors splits))
                 (all (cons (strip-cdrs splits) (strip-cdrs runs)))
                 (names (fty-names all fnames nil))
                 (bases (fty-type-names (append (second (car (last runs)))
                                                (dt-events (third (car (last runs))))
                                                (concat-all (strip-cdrs splits))))))
            (if serrs (mv (msg "gen-fty split: ~x0" serrs) state)
            (let ((state (f-put-global 'fty-gen (list :runs runs :splits splits :fnames fnames :outdir outdir :group (car ids)
                                     :w3t-preds (w3t-preds ids cx)) state)))
              (write-file (concatenate 'string outdir "package.lsp")
                          (list "; GENERATED by translate/idiom/fty/gen -- do not edit."
                                "; W3F: the FTY prototype's names (plan/wasm3-translation-refactor T1)."
                                "(in-package \"ACL2\")")
                          (list (list 'defpkg "W3F"
                                      (list 'set-difference-eq '*acl2-exports*
                                            (list 'quote (acl2::merge-sort-symbol<
                                                          (excluded-exports *acl2-exports* names bases))))))
                          state))))))))))

(defconst *fty-header*
  '("; GENERATED by translate/idiom/fty/gen from translate/il/wasm-3.0.il.sexp -- do"
    "; not edit. Prototype of FTY types for the IL's syntax (plan/wasm3-translation-refactor T1)."
    ""
    "(in-package \"W3F\")"
    ""))

(defun fty-write-runs (runs fnames outdir g state)
  (if (endp runs) (mv nil state)
    (let* ((r (car runs)) (k (first r)))
      (mv-let (erp state)
        (write-file (concatenate 'string outdir g "-" (nat-str k) ".lisp")
                    (append *fty-header*
                            (list (concatenate 'string "; The first " (nat-str k) " cases of each type of the group " g ".")
                                  "(include-book \"leaves\")" ""))
                    (fty-convert (append (fourth r) (dt-events (third r))) fnames)
                    state)
        (if erp (mv erp state) (fty-write-runs (cdr runs) fnames outdir g state))))))

; Phase 2 (current package W3F): write leaves.lisp (from the last run, the
; largest) and instr-K.lisp per run.
(defun fty-write-splits (splits fnames outdir g state)
  (if (endp splits) (mv nil state)
    (let* ((gs (car (car splits)))
           (name (if (natp gs) (nat-str gs) "spec"))
           (what (if (natp gs) (concatenate 'string "families of at most " (nat-str gs))
                   "the spec's families (control, numeric, vector, ...)")))
      (mv-let (erp state)
        (write-file (concatenate 'string outdir g "-split-" name ".lisp")
                    (append *fty-header*
                            (list (concatenate 'string "; All cases of " g "; the non-recursive ones in "
                                               what " (T1 option 2).")
                                  "(include-book \"leaves\")" ""))
                    (fty-convert (cdr (car splits)) fnames)
                    state)
        (if erp (mv erp state) (fty-write-splits (cdr splits) fnames outdir g state))))))

; --- Equality theorems: each FTY recognizer EQUAL to the generated one ------
;
; Written in phase 2 from the converted (W3F) events. Order: the leaf
; wrappers; the helpers the generator compiled for :requires (each the same
; definition as a W3T helper, found by support/equal-support); then the
; group's types in their order, a list type by the W3T helpers that check
; such a list.

(defun w3f (name) (intern$ name "W3F"))

(defun leaf-equalities (evs)
  ;; (mv thms opt-preds)
  (if (endp evs) (mv nil nil)
    (mv-let (thms opts) (leaf-equalities (cdr evs))
      (let ((ev (car evs)))
        (cond ((and (consp ev) (eq (car ev) 'defun)
                    (consp (car (last ev))) (eq (car (car (last ev))) 'ec-call))
               (let* ((name (second ev)) (g (car (second (car (last ev))))) (x (w3f "X")))
                 (mv (cons (list 'defthm (w3f (concatenate 'string (symbol-name name) "-IS-W3T"))
                                 (list 'equal (list name x) (list g x))
                                 :hints (list (list "Goal" :in-theory (list 'enable name))))
                           thms)
                     opts)))
              ((and (consp ev) (eq (car ev) 'defun)
                    (let ((n (symbol-name (second ev))))
                      (and (> (length n) 6) (equal (subseq n (- (length n) 6) (length n)) "-OPT-P"))))
               (mv thms (cons (second ev) opts)))
              (t (mv thms opts)))))))

(defun leaf-wrapped (evs)
  ;; (wrapper-name . W3T recognizer) for the leaf wrappers
  (cond ((endp evs) nil)
        ((and (consp (car evs)) (eq (car (car evs)) 'defun)
              (consp (car (last (car evs)))) (eq (car (car (last (car evs)))) 'ec-call))
         (acons (symbol-name (second (car evs))) (car (second (car (last (car evs)))))
                (leaf-wrapped (cdr evs))))
        (t (leaf-wrapped (cdr evs)))))

(defun leaf-list-equalities (evs wrapped)
  ;; a leaf deflist by the W3T helpers that check such a list
  (cond ((endp evs) nil)
        ((and (consp (car evs)) (symbolp (car (car evs)))
              (equal (symbol-name (car (car evs))) "DEFLIST"))
         (let* ((ev (car evs)) (elt (cadr (member :elt-type ev)))
                (g (cdr (assoc-equal (concatenate 'string (symbol-name elt) "-P") wrapped))))
           (cons (list 'acl2::w3t-lists-equal (w3f (concatenate 'string (symbol-name (second ev)) "-P")) g)
                 (leaf-list-equalities (cdr evs) wrapped))))
        (t (leaf-list-equalities (cdr evs) wrapped))))

(defun aux-equalities (evs)
  (cond ((endp evs) nil)
        ((and (consp (car evs)) (eq (car (car evs)) 'defun))
         (cons (list 'acl2::aux-equal-w3t (second (car evs))) (aux-equalities (cdr evs))))
        (t (aux-equalities (cdr evs)))))

(defun type-equality (name w3t opts induct)
  (let* ((x (w3f "X")) (p (w3f (concatenate 'string (symbol-name name) "-P"))))
    (list 'defthm (w3f (concatenate 'string (symbol-name name) "-P-IS-W3T"))
          (list 'equal (list p x) (list w3t x))
          :hints (list (append (list "Goal" :in-theory (list* 'enable p w3t opts))
                               (and induct (list :induct (list p x))))))))

(defun p-of (name) (w3f (concatenate 'string (symbol-name name) "-P")))

(defun w3t-of (name w3t-preds) (cdr (assoc-equal (symbol-name name) w3t-preds)))

(defun clique-types (members w3t-preds)
  (cond ((endp members) nil)
        ((equal (symbol-name (car (car members))) "DEFLIST") (clique-types (cdr members) w3t-preds))
        (t (cons (list (p-of (second (car members))) (w3t-of (second (car members)) w3t-preds))
                 (clique-types (cdr members) w3t-preds)))))

(defun clique-lists (members w3t-preds)
  (cond ((endp members) nil)
        ((equal (symbol-name (car (car members))) "DEFLIST")
         (cons (list (p-of (second (car members)))
                     (w3t-of (cadr (member :elt-type (car members))) w3t-preds))
               (clique-lists (cdr members) w3t-preds)))
        (t (clique-lists (cdr members) w3t-preds))))

(defun clique-ok (members w3t-preds)
  ;; every non-list member has a W3T recognizer
  (or (endp members)
      (and (or (equal (symbol-name (car (car members))) "DEFLIST")
               (w3t-of (second (car members)) w3t-preds))
           (clique-ok (cdr members) w3t-preds))))

(defun case-arms (body)
  ;; the arms of the family function's (CASE K (tags n) ...)
  (if (and (consp body) (equal (symbol-name (car body)) "CASE")) (cddr body) nil))

(defun tags-of (n arms)
  (cond ((endp arms) nil)
        ((equal (cadr (car arms)) n)
         (if (consp (car (car arms))) (car (car arms)) (list (car (car arms)))))
        (t (tags-of n (cdr arms)))))

(defun family-tags (preds arms k)
  (if (endp preds) nil
    (cons (list (car preds) (tags-of k arms)) (family-tags (cdr preds) arms (1+ k)))))

(defun cond-tag (c)
  ;; TAG of a kind's :COND (AND (CONSP X) (EQ (CAR X) TAG)), else nil
  (and (consp c) (equal (symbol-name (car c)) "AND") (= (len c) 3)
       (consp (third c)) (member-equal (symbol-name (car (third c))) '("EQ" "EQUAL"))
       (keywordp (third (third c))) (third (third c))))

(defun kinds-tags (kinds)
  (cond ((endp kinds) nil)
        ((and (consp (car kinds)) (cond-tag (cadr (member :cond (car kinds)))))
         (cons (cond-tag (cadr (member :cond (car kinds)))) (kinds-tags (cdr kinds))))
        (t (kinds-tags (cdr kinds)))))

(defun rec-tags (members)
  ;; the tags of the clique's flexsum's own (non-family) kinds
  (cond ((endp members) nil)
        ((equal (symbol-name (car (car members))) "DEFFLEXSUM") (kinds-tags (cddr (car members))))
        (t (rec-tags (cdr members)))))

(defun clique-equality (members w3t-preds enables)
  ;; one flag theorem over a deftypes' members (see w3t-clique-equal)
  (let ((types (clique-types members w3t-preds)) (lists (clique-lists members w3t-preds)))
    (append (list 'acl2::w3t-clique-equal
                  (w3f (concatenate 'string (symbol-name (second (car members))) "-EQUAL-FLAG"))
                  types lists)
            ;; a split: ((fty-p tags) ...) and the family function
            (and (cdr enables)
                 (list (family-tags (cdr enables) (case-arms (car (last (car enables)))) 1)
                       (second (car enables))
                       (rec-tags members))))))

(defun group-enables (evs w3t-preds)
  ;; a split: its family function's defun (the one defun, first) and the recognizers
  ;; of its family sums, in order (family k is the k-th):
  (cond ((endp evs) nil)
        ((and (member-equal (symbol-name (car (car evs))) '("DEFTAGSUM" "DEFPROD" "DEFFLEXSUM"))
              (not (w3t-of (second (car evs)) w3t-preds)))
         (cons (p-of (second (car evs))) (group-enables (cdr evs) w3t-preds)))
        ((eq (car (car evs)) 'defun) (cons (car evs) (group-enables (cdr evs) w3t-preds)))
        (t (group-enables (cdr evs) w3t-preds))))

(defun group-equalities (evs w3t-preds opts enables)
  (if (endp evs) nil
    (let* ((ev (car evs)) (head (symbol-name (car ev))))
      (append
       (cond ((equal head "DEFLIST")
              (let ((elt (cadr (member :elt-type ev))))
                (list (list 'acl2::w3t-lists-equal (w3f (concatenate 'string (symbol-name (second ev)) "-P"))
                            (cdr (assoc-equal (symbol-name elt) w3t-preds))))))
             ((member-equal head '("DEFTAGSUM" "DEFPROD" "DEFFLEXSUM"))
              (let ((w (cdr (assoc-equal (symbol-name (second ev)) w3t-preds))))
                (and w (list (type-equality (second ev) w opts nil)))))
             ((and (equal head "DEFTYPES") (= (len (cddr ev)) 1))   ; one self-recursive type
              (let* ((sub (third ev)) (w (cdr (assoc-equal (symbol-name (second sub)) w3t-preds))))
                (and w (list (type-equality (second sub) w opts t)))))
             ((and (equal head "DEFTYPES") (clique-ok (cddr ev) w3t-preds))
              (list (clique-equality (cddr ev) w3t-preds enables)))
             ((member-equal head '("DEFUN" "DEFTHM" "IN-THEORY")) nil)
             (t (list (list 'value-triple (list 'quote (list :not-yet head))))))
       (group-equalities (cdr evs) w3t-preds opts enables)))))

(defun write-equal-book (file book leaves aux evs w3t-preds up state)
  (mv-let (lthms opts) (leaf-equalities leaves)
    (write-file file
                (append *fty-header*
                        (list (concatenate 'string "; Each FTY recognizer of " book
                                           " EQUAL to the generated one.")
                              (concatenate 'string "(include-book \"" book "\")")
                              (concatenate 'string "(include-book \"" up
                                           "idiom/fty/support/equal-support\")")
                              ""))
                (append lthms (leaf-list-equalities leaves (leaf-wrapped leaves))
                        (aux-equalities aux)
                        (group-equalities evs w3t-preds opts (group-enables evs w3t-preds)))
                state)))

(defun write-split-equal-books (splits leaves aux w3t-preds fnames outdir g up state)
  (if (endp splits) (mv nil state)
    (let* ((gs (car (car splits)))
           (book (concatenate 'string g "-split-" (if (natp gs) (nat-str gs) "spec"))))
      (mv-let (erp state)
        (write-equal-book (concatenate 'string outdir book "-equal.lisp") book leaves aux
                          (fty-convert (cdr (car splits)) fnames) w3t-preds up state)
        (if erp (mv erp state)
          (write-split-equal-books (cdr splits) leaves aux w3t-preds fnames outdir g up state))))))

(defun up-dirs (s i n)
  ;; "../" for each "/" in S from I on
  (cond ((>= i n) "")
        ((eql (char s i) #\/) (concatenate 'string "../" (up-dirs s (1+ i) n)))
        (t (up-dirs s (1+ i) n))))

(defun fty-phase2 (state)
  (let* ((gen (@ fty-gen)) (runs (cadr (member :runs gen)))
         (fnames (cadr (member :fnames gen))) (outdir (cadr (member :outdir gen)))
         (g (string-downcase (cadr (member :group gen))))
         (up (up-dirs outdir 0 (length outdir))))
    (mv-let (erp state)
      (write-file (concatenate 'string outdir "leaves.lisp")
                  (append *fty-header*
                          (list (concatenate 'string "; The types the group " g " refers to, as fixtypes around their generated recognizers.")
                                (concatenate 'string "(include-book \"" up "gen/wasm-3.0/wasm3\")")
                                "(include-book \"centaur/fty/top\" :dir :system)"
                                ""))
                  (fty-convert (second (car (last runs))) fnames)
                  state)
      (if erp (mv erp state)
        (mv-let (erp state) (fty-write-runs runs fnames outdir g state)
          (if erp (mv erp state)
            (mv-let (erp state) (fty-write-splits (cadr (member :splits gen)) fnames outdir g state)
              (if erp (mv erp state)
                (let* ((r (car (last runs)))
                       (k (nat-str (first r)))
                       (leaves (fty-convert (second r) fnames))
                       (aux (fty-convert (fourth r) fnames))
                       (evs (fty-convert (dt-events (third r)) fnames)))
                  (mv-let (erp state)
                    (write-equal-book (concatenate 'string outdir g "-" k "-equal.lisp")
                                      (concatenate 'string g "-" k) leaves aux evs
                                      (cadr (member :w3t-preds gen)) up state)
                    (if erp (mv erp state)
                      (write-split-equal-books (cadr (member :splits gen)) leaves aux
                                               (cadr (member :w3t-preds gen)) fnames outdir g up
                                               state))))))))))))
