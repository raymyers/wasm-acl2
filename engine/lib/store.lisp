; License: MIT. See the file LICENSE at the top of the repository.
;
; The store as the specification reads it. The specification's store is an
; FTY product: (STORE->FUNCS s) is the fifth field of S by position, fixed
; to its type. The engine's proofs read and write fields with the record
; operations WRT::%GET-FIELD and WRT::%PUT-FIELD (lib/records). The two
; agree on a store that has its ten fields in the specification's order,
; which is STORE-FIELDS-P; on such a store
;   (store->F s)               = (F-fix (%get-field s :F))
;   (store-fields-p (%put-field s :F v))
; and the same for a memory instance (MEMINST-FIELDS-P: :TYPE, :BYTES).
; Every proof here runs in a theory of the definitions it names and nothing
; else: in the default theory the FTY rules of the specification make the
; same goals run past 2,000,000 prover steps.
(in-package "WE")
(include-book "../machine/machine")
(include-book "records")

(defun fields-are (keys a)
  (declare (xargs :guard t))
  (if (atom keys)
      (null a)
    (and (consp a) (consp (car a)) (equal (car (car a)) (car keys))
         (fields-are (cdr keys) (cdr a)))))

(defconst *store-fields*
  '(:tags :globals :mems :tables :funcs :datas :elems :structs :arrays :exns))

; A store record has its ten fields, in the specification's order. (Stores
; made by $instantiate do; the stobj machine keeps this as part of its
; invariant.)
(defun store-fields-p (s)
  (declare (xargs :guard t))
  (and (consp s) (fields-are *store-fields* (cdr s))))

(defun meminst-fields-p (m)
  (declare (xargs :guard t))
  (and (consp m) (fields-are '(:type :bytes) (cdr m))))

(deflabel store-anchor)

(deftheory record-theory
  (union-theories (theory 'minimal-theory)
    (union-theories (executable-counterpart-theory 'store-anchor)
      '(store-fields-p meminst-fields-p fields-are wrt::%get-field wrt::%put-field
        assoc-equal put-assoc-equal alistp member-equal car-cons cdr-cons))))

; (T->F x) = (FIX (%get-field x :F)) for a record X of type T with FIELDS-P
(defun accessor-lemma (type field fix fields-p)
  (declare (xargs :mode :program))
  (let* ((acc (intern-in-package-of-symbol
               (concatenate 'string (symbol-name type) "->" (symbol-name field)) 'w3t::here))
         (acc$ (intern-in-package-of-symbol
                (concatenate 'string (symbol-name acc) "$INLINE") 'w3t::here))
         (name (intern-in-package-of-symbol
                (concatenate 'string (symbol-name acc) "-WHEN-FIELDS") 'we::here)))
    `(defthm ,name
       (implies (,fields-p x)
                (equal (,acc x) (,fix (wrt::%get-field x ,field))))
       :hints (("Goal" :in-theory (union-theories (theory 'record-theory) '(,acc$)))))))

(defun accessor-lemma-list (type fields-p field-fixes)
  (declare (xargs :mode :program))
  (if (atom field-fixes) nil
    (cons (accessor-lemma type (car (car field-fixes)) (cadr (car field-fixes)) fields-p)
          (accessor-lemma-list type fields-p (cdr field-fixes)))))

(defmacro accessor-lemmas (type fields-p &rest field-fixes)
  `(progn ,@(accessor-lemma-list type fields-p field-fixes)))

(accessor-lemmas w3t::store store-fields-p
  (:tags w3t::taginst-list-fix) (:globals w3t::globalinst-list-fix)
  (:mems w3t::meminst-list-fix) (:tables w3t::tableinst-list-fix)
  (:funcs w3t::funcinst-list-fix) (:datas w3t::datainst-list-fix)
  (:elems w3t::eleminst-list-fix) (:structs w3t::structinst-list-fix)
  (:arrays w3t::arrayinst-list-fix) (:exns w3t::exninst-list-fix))

(accessor-lemmas w3t::meminst meminst-fields-p
  (:type w3t::memtype-fix) (:bytes w3t::byte-list-fix))

; writing a field keeps the fields
(defthm store-fields-p-of-put-field
  (implies (and (store-fields-p s) (member-equal k *store-fields*))
           (store-fields-p (wrt::%put-field s k v)))
  :hints (("Goal" :in-theory (theory 'record-theory))))

; the same, for a field that is known to be there
(defthm store-fields-p-of-put-field-other
  (implies (and (store-fields-p s) (assoc-equal k (cdr s)))
           (store-fields-p (wrt::%put-field s k v)))
  :hints (("Goal" :in-theory (theory 'record-theory))))

(defthm meminst-fields-p-of-put-field
  (implies (and (meminst-fields-p m) (member-equal k '(:type :bytes)))
           (meminst-fields-p (wrt::%put-field m k v)))
  :hints (("Goal" :in-theory (theory 'record-theory))))

; a record with its fields is a record of lib/records
(defthm record-when-store-fields-p
  (implies (store-fields-p s)
           (and (consp s) (alistp (cdr s))))
  :hints (("Goal" :in-theory (theory 'record-theory)))
  :rule-classes :forward-chaining)

(defthm record-when-meminst-fields-p
  (implies (meminst-fields-p m)
           (and (consp m) (alistp (cdr m))))
  :hints (("Goal" :in-theory (theory 'record-theory)))
  :rule-classes :forward-chaining)

; the record operations, closed
(defthm get-field-of-put-field
  (implies (and (consp r) (alistp (cdr r)))
           (equal (wrt::%get-field (wrt::%put-field r k v) k2)
                  (if (equal k k2) v (wrt::%get-field r k2))))
  :hints (("Goal" :in-theory (enable wrt::%get-field wrt::%put-field))))

(defthm consp-put-field
  (implies (and (consp r) (alistp (cdr r)))
           (and (consp (wrt::%put-field r k v)) (alistp (cdr (wrt::%put-field r k v)))))
  :hints (("Goal" :in-theory (enable wrt::%get-field wrt::%put-field))))

(defthm put-field-of-put-field-same
  (equal (wrt::%put-field (wrt::%put-field r k a) k b) (wrt::%put-field r k b))
  :hints (("Goal" :in-theory (enable wrt::%put-field))))

(defthm put-field-commute
  (implies (and (consp r) (alistp (cdr r)) (assoc-equal k1 (cdr r)) (assoc-equal k2 (cdr r))
                (not (equal k1 k2)))
           (equal (wrt::%put-field (wrt::%put-field r k1 a) k2 b)
                  (wrt::%put-field (wrt::%put-field r k2 b) k1 a)))
  :hints (("Goal" :in-theory (enable wrt::%put-field)))
  :rule-classes ((:rewrite :loop-stopper ((k2 k1)))))

(defthm assoc-when-store-fields-p
  (implies (and (store-fields-p s) (member-equal k *store-fields*))
           (assoc-equal k (cdr s)))
  :hints (("Goal" :in-theory (theory 'record-theory))))

; the state (store; frame) of a configuration
(defthm $s-of-state
  (equal (w3t::$s (list :|%;%| s f)) s)
  :hints (("Goal" :in-theory (enable w3t::$s w3t::$store))))
(defthm $f-of-state
  (equal (w3t::$f (list :|%;%| s f)) f)
  :hints (("Goal" :in-theory (enable w3t::$f w3t::$frame))))
(defthm $sof-of-state
  (equal (w3t::$sof (list :|%;%| s f)) s)
  :hints (("Goal" :in-theory (enable w3t::$sof w3t::$store))))
(defthm $fof-of-state
  (equal (w3t::$fof (list :|%;%| s f)) f)
  :hints (("Goal" :in-theory (enable w3t::$fof w3t::$frame))))

(in-theory (disable store-fields-p meminst-fields-p fields-are))
