(in-package "W3F")
;; T1 type forms: subtypes as inclusion theorems, an alias as a fixtype over
;; its target (not generated; certify from translate/idiom/fty/typeuse).
(include-book "typeuse-100")
(defthm storagetype-p-when-valtype-p
  (implies (valtype-p x) (storagetype-p x))
  :hints (("Goal" :in-theory (enable valtype-p storagetype-p))))
(defthm heaptype-p-when-typeuse-p
  (implies (typeuse-p x) (heaptype-p x))
  :hints (("Goal" :in-theory (enable typeuse-p heaptype-p))))
;; an alias of an FTY type: the alias name over the target's functions
(fty::deffixtype tagtype :pred typeuse-p :fix typeuse-fix :equiv typeuse-equiv)
(fty::defprod tagtype-user ((tag tagtype)) :layout :list)
(defthm tagtype-user-of-alias
  (equal (tagtype-user->tag (tagtype-user '(:rec 3))) '(:rec 3)))
