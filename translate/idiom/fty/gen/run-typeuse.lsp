; Run from translate/:  acl2 < idiom/fty/gen/run-typeuse.lsp
; FTY types for the recursive group typeuse ... rectype (T1, the IL's type
; forms): writes idiom/fty/typeuse/{package.lsp,leaves.lisp,typeuse-100.lisp}.
(set-ld-error-action (quote (:exit 1)) state)
(ld "package.lsp")
(include-book "idiom/fty/gen/gen-fty")
(include-book "gen/wasm-3.0/wasm3")
(include-book "centaur/fty/top" :dir :system)
(in-package "IL2ACL2")
(mv-let (erp state)
  (fty-phase1 '(:version "3.0" :il "il/wasm-3.0.il.sexp" :config "config/wasm-3.0.lsp")
              '("typeuse" "heaptype" "valtype" "storagetype" "fieldtype" "comptype"
                "subtype" "rectype")
              '(100) nil "idiom/fty/typeuse/" state)
  (if erp
      (prog2$ (cw "~%gen-fty phase 1 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase1-ok state)))
(ld "idiom/fty/typeuse/package.lsp")
(acl2::set-current-package "W3F" state)
(mv-let (erp state)
  (il2acl2::fty-phase2 state)
  (if erp
      (prog2$ (cw "~%gen-fty phase 2 FAILED:~%~@0~%" erp) (mv (good-bye 1) nil state))
    (mv nil :phase2-ok state)))
(good-bye 0)
