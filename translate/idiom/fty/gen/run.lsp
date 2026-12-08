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
                ;; the spec's groups of instr (1.3-syntax.instructions.spectec,
                ;; 4.0-execution.configurations.spectec), small ones merged
                (("CONTROL" "NOP" "UNREACHABLE" "DROP" "SELECT" "BR" "BR_IF" "BR_TABLE"
                  "BR_ON_NULL" "BR_ON_NON_NULL" "BR_ON_CAST" "BR_ON_CAST_FAIL" "CALL" "CALL_REF"
                  "CALL_INDIRECT" "RETURN" "RETURN_CALL" "RETURN_CALL_REF" "RETURN_CALL_INDIRECT"
                  "THROW" "THROW_REF")
                 ("VARIABLE" "LOCAL.GET" "LOCAL.SET" "LOCAL.TEE" "GLOBAL.GET" "GLOBAL.SET")
                 ("TABLE" "TABLE.GET" "TABLE.SET" "TABLE.SIZE" "TABLE.GROW" "TABLE.FILL"
                  "TABLE.COPY" "TABLE.INIT" "ELEM.DROP")
                 ("MEMORY" "LOAD" "STORE" "VLOAD" "VLOAD_LANE" "VSTORE" "VSTORE_LANE" "MEMORY.SIZE"
                  "MEMORY.GROW" "MEMORY.FILL" "MEMORY.COPY" "MEMORY.INIT" "DATA.DROP")
                 ("REF" "REF.NULL" "REF.IS_NULL" "REF.AS_NON_NULL" "REF.EQ" "REF.TEST" "REF.CAST"
                  "REF.FUNC" "REF.I31" "I31.GET" "STRUCT.NEW" "STRUCT.NEW_DEFAULT" "STRUCT.GET"
                  "STRUCT.SET" "ARRAY.NEW" "ARRAY.NEW_DEFAULT" "ARRAY.NEW_FIXED" "ARRAY.NEW_DATA"
                  "ARRAY.NEW_ELEM" "ARRAY.GET" "ARRAY.SET" "ARRAY.LEN" "ARRAY.FILL" "ARRAY.COPY"
                  "ARRAY.INIT_DATA" "ARRAY.INIT_ELEM" "EXTERN.CONVERT_ANY" "ANY.CONVERT_EXTERN")
                 ("NUM" "CONST" "UNOP" "BINOP" "TESTOP" "RELOP" "CVTOP")
                 ("VEC" "VCONST" "VVUNOP" "VVBINOP" "VVTERNOP" "VVTESTOP" "VUNOP" "VBINOP"
                  "VTERNOP" "VTESTOP" "VRELOP" "VSHIFTOP" "VBITMASK" "VSWIZZLOP" "VSHUFFLE"
                  "VEXTUNOP" "VEXTBINOP" "VEXTTERNOP" "VNARROW" "VCVTOP" "VSPLAT"
                  "VEXTRACT_LANE" "VREPLACE_LANE")
                 ("ADMIN" "TRAP" "REF.I31_NUM" "REF.NULL_ADDR" "REF.STRUCT_ADDR" "REF.ARRAY_ADDR"
                  "REF.FUNC_ADDR" "REF.EXN_ADDR" "REF.HOST_ADDR" "REF.EXTERN")))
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
