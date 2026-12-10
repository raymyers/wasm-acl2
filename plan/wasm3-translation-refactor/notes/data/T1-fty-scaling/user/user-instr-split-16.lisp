; A user's book over instr (T1 option 2 measurement). Copy into translate/idiom/fty to certify.
(in-package "W3F")
(include-book "instr-split-16")
(include-book "std/util/define" :dir :system)

(acl2::defines instr-size
  (acl2::define instr-size ((x instr-p))
    :measure (instr-count x)
    :returns (n natp)
    (instr-case x
      :block (+ 1 (instrs-size (instr-block->instr-star x)))
      :loop (+ 1 (instrs-size (instr-loop->instr-star x)))
      :ifelse (+ 1 (instrs-size (instr-ifelse->instr-star x))
                 (instrs-size (instr-ifelse->instr-star-2 x)))
      :otherwise 1))
  (acl2::define instrs-size ((x instr-list-p))
    :measure (instr-list-count x)
    :returns (n natp)
    (if (atom x) 0 (+ (instr-size (car x)) (instrs-size (cdr x)))))
  acl2::///
  (fty::deffixequiv-mutual instr-size))

(defthm instr-size-positive
  (< 0 (instr-size x))
  :hints (("Goal" :expand ((instr-size x))))
  :rule-classes :linear)

