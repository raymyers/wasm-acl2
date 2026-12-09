; il2acl2 configuration for the idiomatic 3.0 output only (`make gen SPEC=3.0
; STYLE=idiom`; plan/wasm3-translation-refactor T3). Kept apart from
; wasm-3.0.lsp so that today's output (whose header lists that file's
; entries) does not change.
(
 (:families "instr"
  :table (("CONTROL" "parametric" "br" "call" "exn")
          ("VARIABLE" "local" "global")
          ("TABLE" "table" "elem")
          ("MEMORY" "memory" "data")
          ("REF" "ref" "func" "i31" "struct" "array" "extern")
          ("NUM" "num")
          ("VEC" "vec")
          ("ADMIN" "admin"))
  :reason "instr has 116 cases; as one FTY sum it certifies in about 65 s, growing as n^2.3, and includes in 1.6 s. Split into the spec's families (the fragments syntax instr/num, instr/vec, ... of 1.3-syntax.instructions, and instr/admin of 4.0-execution.configurations; il/wasm-3.0.fragments.lsp), 38 s and 0.46 s (T1-fty-scaling, user decision 2026-12-08: option 2). Each family is a list of fragments; the small fragments are merged by hand.")
)
