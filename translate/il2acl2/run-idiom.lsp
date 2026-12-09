; Run the translator for the idiomatic output (plan/wasm3-translation-refactor
; T3): from translate/,
;   { echo '(assign il2acl2-target (quote (... :style :idiom :witness-pkg "W3T" ...)))';
;     echo '(include-book "gen/wasm-3.0/wasm3")'; cat il2acl2/run-idiom.lsp; } | acl2
; (`make gen SPEC=3.0 STYLE=idiom` does this). As run.lsp, with the FTY types
; put into the parts between the phases (il2acl2/fty.lisp, fty-idiom). The
; included book is today's certified output, whose recognizers decide the
; witnesses of the types. Exits 1 on error.
(set-ld-error-action (quote (:exit 1)) state)
(ld "package.lsp")
(include-book "il2acl2/fty")
(include-book "centaur/fty/portcullis" :dir :system) ; the FTY package
(in-package "IL2ACL2")
(mv-let (erp state)
  (gen-phase1 (@ acl2::il2acl2-target) state)
  (if erp
      (prog2$ (cw "~%il2acl2 phase 1 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase1-ok state)))
(mv-let (erp state)
  (fty-idiom (@ acl2::il2acl2-target) state)
  (if erp
      (prog2$ (cw "~%il2acl2 FTY phase FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :fty-ok state)))
(ld (concatenate 'string (tgt :outdir (@ acl2::il2acl2-target)) "package.lsp"))
(acl2::set-current-package (tgt :pkg (@ acl2::il2acl2-target)) state)
(mv-let (erp state)
  (il2acl2::gen-phase2 state)
  (if erp
      (prog2$ (cw "~%il2acl2 phase 2 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase2-ok state)))
(good-bye 0)
