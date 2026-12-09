; The FTY types of the idiomatic output (plan/wasm3-translation-refactor T3
; S2; il2acl2/fty.lisp), after the main run (run.lsp) wrote <outdir>: from
; translate/,
;   { echo '(assign il2acl2-target (quote (... :style :idiom :fty-pkg "W3SF" ...)))';
;     echo '(include-book "gen/wasm-3.0/wasm3")'; cat il2acl2/run-fty.lsp; } | acl2
; (`make gen SPEC=3.0 STYLE=idiom` does this). The included book is today's
; certified output, whose recognizers decide the witnesses. Writes
; <outdir>{package-fty.lsp,syntax.lisp}. Exits 1 on error.
(set-ld-error-action (quote (:exit 1)) state)
(ld "package.lsp")
(include-book "il2acl2/fty")
(include-book "centaur/fty/portcullis" :dir :system) ; the FTY package
(in-package "IL2ACL2")
(ld (concatenate 'string (tgt :outdir (@ acl2::il2acl2-target)) "package.lsp"))
(mv-let (erp state)
  (fty-phase1 (@ acl2::il2acl2-target) state)
  (if erp
      (prog2$ (cw "~%il2acl2 FTY phase 1 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase1-ok state)))
(ld (concatenate 'string (tgt :outdir (@ acl2::il2acl2-target)) "package-fty.lsp"))
(acl2::set-current-package (tgt :fty-pkg (@ acl2::il2acl2-target)) state)
(mv-let (erp state)
  (il2acl2::fty-phase2 state)
  (if erp
      (prog2$ (cw "~%il2acl2 FTY phase 2 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase2-ok state)))
(good-bye 0)
