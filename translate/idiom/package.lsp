; W3I: hand-written idiomatic versions of a sample of generated W3T
; functions (translate/idiom/NOTES.md). Imports the ACL2 exports unchanged
; (so LEN is ACL2's LEN, unlike in W3T), B* from std, and the W3T and WRT
; names the sample calls.
(in-package "ACL2")
(defpkg "W3I"
  (union-eq *acl2-exports*
            '(b* acl2::unless acl2::when
              wrt::%get-field wrt::%comp
              w3t::val-p w3t::inn-p w3t::fnn-p w3t::vnn-p
              w3t::$fzero w3t::$size w3t::$binop_ w3t::$local w3t::$with_local
              w3t::blocktype_ok w3t::instrs_ok
              w3t::gram/bblocktype w3t::gram/blabelidx w3t::gram/blocalidx
              w3t::gram/bi32 w3t::gram/bu32 w3t::gram/bvaltype)))
