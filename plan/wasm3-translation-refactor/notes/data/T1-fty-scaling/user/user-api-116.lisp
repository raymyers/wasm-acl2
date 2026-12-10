; A user's book over instr (T1 option 2 measurement). Copy into translate/idiom/fty to certify.
(in-package "W3F")
(include-book "instr-116")
(include-book "std/util/define" :dir :system)
(include-book "std/util/define" :dir :system)

(acl2::define const-type ((x instr-p))
  (instr-case x
    :const (instr-const->numtype x)
    :otherwise nil))

(defthm const-type-of-instr-const
  (equal (const-type (instr-const nt c)) (instr-const->numtype (instr-const nt c)))
  :hints (("Goal" :in-theory (enable const-type))))
