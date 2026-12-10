; Run from translate/:  acl2 < idiom/fty/gen/run.lsp
; Writes idiom/fty/{package.lsp,leaves.lisp,instr-K.lisp}. Needs the
; certified gen/wasm-3.0 (its recognizers decide the witnesses).
(set-ld-error-action (quote (:exit 1)) state)
(ld "package.lsp")
(include-book "idiom/fty/gen/gen-fty")
(include-book "gen/wasm-3.0/wasm3")
(include-book "centaur/fty/top" :dir :system)
(in-package "IL2ACL2")
(mv-let (erp state)
  (fty-phase1 '(:version "3.0" :il "il/wasm-3.0.il.sexp" :config "config/wasm-3.0.lsp")
              '("instr") '(29 58 87 116)
              '(8 16 32
                ;; the spec's families: each family is a list of fragments of
                ;; syntax instr (fragments-3.0.lsp, made by fragments.sh from
                ;; the pinned source); small fragments merged by hand
                (:fragments "idiom/fty/gen/fragments-3.0.lsp"
                 (("CONTROL" "parametric" "br" "call" "exn")
                  ("VARIABLE" "local" "global")
                  ("TABLE" "table" "elem")
                  ("MEMORY" "memory" "data")
                  ("REF" "ref" "func" "i31" "struct" "array" "extern")
                  ("NUM" "num")
                  ("VEC" "vec")
                  ("ADMIN" "admin"))))
              "idiom/fty/" state)
  (if erp
      (prog2$ (cw "~%gen-fty phase 1 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase1-ok state)))
(ld "idiom/fty/package.lsp")
(acl2::set-current-package "W3F" state)
(mv-let (erp state)
  (il2acl2::fty-phase2 state)
  (if erp
      (prog2$ (cw "~%gen-fty phase 2 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase2-ok state)))
(good-bye 0)
