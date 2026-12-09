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
 (:derived-check "Step_read"
  :reason "T3 L2 (notes/T3-derived-check.md). Step_read is a function of the configuration: each rule's result is computed from it, and the output variant STEP_READ/SPLIT drops no rule. It is in the mode :multi only because it calls Ref_ok, and no generated function calls its check variant. The check STEP_READ (config, instr*) is therefore defined from the output variant, (equal (STEP_READ/SPLIT config) (list instr*)), and the 103 rule functions and 37 helpers of the check variant go. This is not the literal check: 28 Step_read rules have the premise `otherwise`, which the translator reads as the order of the rules; the literal check tries every rule on its own and so accepts the result of an `otherwise` rule where an earlier rule applies (br_on_cast-fail on a cast that succeeds). The derived check accepts the first applicable rule's result only.")
)
