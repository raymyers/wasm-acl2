# WebAssembly 3.0 translation refactor: idiomatic output

> **Goal**: `il2acl2` emits ACL2 for the 3.0 semantics that a person can
> read: FTY types for the syntax, rules in standard idioms (`case-match`,
> `b*`, FTY's `-case`, accessors and binders), no new macros. It stays a
> faithful translation of the SpecTec rules. Where the new output replaces
> the literal translation, the build proves it equal, or tests it where a
> proof isn't possible (program mode).
>
> **Non-interference**: generated code is never edited by hand. Changes go
> through the translator (`translate/il2acl2/`, `translate/rt/`, config).
> Everything that certifies or passes today (`make all`, `make -C translate
> check-3.0`, `engine/`, the demo) still does at every step, or the step
> says which user decision changed that.
>
> **Status: T0–T4 done but for one open item** (the sequence splits of T3; L5 and L6 cancelled by the user). **Since the consolidation of 2026-12-09 (`7de1b4e`, user decision) the refactored output is the only one on `main`**: see "Consolidation" below, which supersedes T4's "alongside" and every mention below of `gen/wasm-3.0-idiom`, package `W3S`, `STYLE=idiom`, `check-3.0`, `translate/idiom/` and the 1.0 gate. Those entries are kept as the record of how the work went; the old phases are in the `old-phases` branch. Per-session
> procedure: [step.md](step.md). Notes: [notes/](notes/README.md). Prompts
> behind this plan: [seed.md](seed.md).

## Consolidation (2026-12-09)

- **One output.** `translate/gen/wasm-3.0`, package `W3T`, is the refactored output (the names the old-style output had, so the tests, the demo and the engine keep theirs). `make -C translate check` is the only gate: IL up to date, deterministic generation, certification, the six test books (numerics and SIMD run on the output directly) and the mode manifest.
- **Removed from `main`:** the old-style 3.0 output and its gates, the 1.0 and 2.0 targets, `translate/idiom/`, the hand-written 1.0 port, the Nix packages and checks of 1.0 and 2.0, and the plans `wasm1-translation`, `wasm3-translation-prep`, `wasm3-translation`.
- **The generator no longer needs the old output.** It asked the old output's recognizers which example values a type accepts; the answers are now a checked-in record, `config/wasm-3.0-witness.lsp`. Output byte-identical to before (after the package rename); generation takes 8 s. Since 2026-12-10 the record holds only the 92 witnesses the generator uses (one per leaf type and per case with a `:require`) and the list of guard-verified leaf recognizers, 138 lines kept by hand; the candidate search is gone from the translator, and a type the record does not cover stops generation with `:no-witness`. Output byte-identical again.
- **Each function is written in the form that certifies.** `config/wasm-3.0-admit.lsp` records, per function, guards verified / logic / program and the measure that worked; `make -C translate admit` rewrites it (about 15 min). Certification: 601 → 229 CPU s.
- **Measured on the consolidated output:** 1,761 functions, 743 guards verified, 916 logic, 102 program; 37,998 lines; official suite 64,013 of 64,018, per-script results identical to the run before the consolidation (1 h 01 min, 6 jobs).
- **`engine/` migrated (2026-12-10).** `make -C engine check` passes on the consolidated output: 37 books, no `skip-proofs`, no `defaxiom`; the statements of T1, T2, T3 are unchanged. Under them, the input hypothesis `config-shape-p` now asks for the store's ten fields in the specification's order (the typed accessors read by position), where it asked only that each be present. `make -C engine slides`: all 7 slides identical to V8, T3's hypotheses hold for all 12 runs.
- **Engine speed, measured on the slides (7 slides, sum of the per-slide times):** 1,854 ms on the old-style output (2026-11-18); 11,312 ms on the consolidated output as migrated; 3,504 ms with the type checks of store, frame and module instance memoized (`engine/run.lisp`). The typed accessors have their type as guard, and the engine applies the rules through `ec-call`, so each rule application checks its store and frame.
- **`demo/` migrated (2026-12-10).** The extractor includes the certified books, expands the ACL2 macros by their own definitions and takes the functions of the FTY types from the ACL2 world; it keeps the `:exec` form of every `mbe` and does not check guards (demo/README.md, "Guards"). `make -C demo check` passes: 8,724 numeric and 1,008 SIMD vectors, 119 shim unit values, the conformance subset (6,896 of 6,896 commands with ACL2's verdict; with `call_indirect`, 7,057 of 7,057), the page in Chromium and Firefox, lines and rule chains.

## Current state

- **The sample** (`translate/idiom/`):
  - `sample.lisp` has idiomatic versions of ten generated functions covering
    diverse rule kinds. Eight are proved equal to the generated function;
    two program-mode ones are tested (42 cases). It certifies under 8.7 and
    under ACL2 master.
  - `NOTES.md` records the findings: what makes the output long, the style,
    proof costs, two faithfulness observations, and why `definductive` was
    dropped.
- **ACL2 master is the default** (`packages.acl2` in `flake.nix`, since T0,
  [T0-switch](notes/T0-switch.md)):
  - Pinned to `fa78e6b` (2026-12-08), with FTY and every system book the
    repository includes certified. The MCP server, the dev shell, `nix build`
    and the flake checks use it; `acl2-next` and the 8.7 package are gone.
  - Every gate passes under it with the same results as under 8.7
    ([T0-master](notes/T0-master.md), [T0-switch](notes/T0-switch.md)). The
    demo needed one change: the JSCL shim defines `ACL2::COERCE` (split from
    CL's in ACL2 8.8).
  - A tree with certificates made by 8.7 fails to build: remove them first
    (T0-switch §3 has the command; not the top-level `make clean`, which
    deletes tracked `*.out` files). The main tree's `translate/` was
    recertified under master during T3 (`gen/wasm-3.0`, `gen/wasm-3.0-idiom`,
    the 3.0 tests).
  - An MCP server started before the switch runs 8.7 until Claude Code
    restarts.
- **S4 is done before S3c** (user decision 2026-12-08: "Go ahead and do
  S4"; [T3-fty-accessors](notes/T3-fty-accessors.md)):
  - Record reads whose record type is known (from a binder `C : context`,
    a def's result type, or the enclosing field's type) use the FTY
    accessor: 753 reads, 67 accessors (`CONTEXT->LOCALS`,
    `FRAME->MODULE`); 87 stay `%GET-FIELD` (inside updates, or type
    unknown). Today's output never sees it (the compiler marks the read
    only with `:style :idiom`; `fty-idiom` resolves the mark).
  - Each of the 67 accessors has a proved bridge, `(implies (context-p x)
    (equal (context->locals x) (%get-field x :locals)))` (`:rule-classes
    nil`). With accessors mapped back, the output equals S3b's form for
    form. So the semantics differ only off-type, where the accessor reads
    the default record.
  - 3.0 tests against the idiom output: builtins 26/26, subtyping 46/46,
    typing 24/24, as today's.
  - 26 functions lose verified guards (the accessor's guard is its
    record's recognizer): one more reason for S3c. Program mode unchanged.
    Certifies in 13 min 16 s.
  - **Dropped (user decision 2026-12-08)**: FTY accessors on instructions
    in typing rules, which S4 also named. Those rules keep their
    `case-match` patterns (`(:LOCAL.SET X)`), for these reasons:
    - T2 measured FTY heads at 10–15 lines against 6;
    - patterns are guard-safe on any input, while accessors carry an
      `instr-p` guard (S3c);
    - patterns check exactly what the literal translation checks;
    - it can be added later if a proof needs it.

    Per-kind dispatch in a typing relation (a `case` on the tag) is
    a separate T3 item (below), and needs no FTY.
- **Spot check of the idiom output (2026-12-08, after S3b), not yet scheduled:**
  - The rules read like `translate/idiom/sample.lisp`. The FTY types add
    nothing a reader sees in the rules beyond the type tests and S4's
    record accessors. The gain still to come is shapes of computed values
    (`%T572` in `Instr_ok/local.set`) and inline option checks
    (`(OR (NULL T-STAR-OPT) (AND (CONSP …) …))`).
  - Leaf guards: 31 generated leaf recognizers (`U32-P` through `UN-P`,
    whose `(EXPT 2 N)` doesn't verify) have unverified guards. So their
    fixtypes use wrappers (`U32-P/FTY`), and the basic facts
    (`NATP-WHEN-U32-P`) are stated about the wrapper, not about the `U32-P`
    the rules call. Making those recognizers guard-verifiable (a `natp`
    guard on `UN-P`'s N, say) removes the wrappers and puts the facts where
    they help. This is small, and was recommended before S3c
    (T3-fty-guards finding 1).
    S3c did not need it: the FTY field types, and so the inversion
    lemmas and the guards, use the wrapper, and the facts about the wrapper
    apply (T3-rule-guards).
  - Failed guard attempts overrun the config's 20 s time limit (up to 80 s
    in `4_3`, T3-fty-guards finding 4). A prover step limit in place of the
    time limit would make them stop quickly.
  - 150 `SET-VERIFY-GUARDS-EAGERNESS` toggles around the FTY units
    (cosmetic): explicit `:verify-guards t` on the FTY defuns would remove
    them.
  - Records are long (a 2-field `DEFFLEXSUM` is 15–20 lines) because the
    `:%REC` alist shape is spelled out. That is tied to the open
    representation decision.
- **S3c is done** ([T3-rule-guards](notes/T3-rule-guards.md)): relation,
  rule and def functions of the idiom output get a `:guard` from their IL
  signature (`(and (context-p c^u) (instr-p %a1) (instrtype-p %a2))`),
  kept only where it verifies (`%TRY-GUARDED-T` in `rt/builtins-3.0.lisp`
  falls back to no guard). 400 forward-chaining inversion lemmas (398
  proved) give the field types that `case-match` patterns take apart.
  - 1,189 functions get a guard; 414 keep it. Modes `:guards` 760 → 784
    (87 gained, 63 lost), program mode unchanged. `Instr_ok` rules 32 → 51.
  - Certifies in 18 min 11 s against 12 min 34 s for S4 (same run):
    `4_3` 582.7 s against 300.5 s, failed guarded attempts.
  - 3.0 tests on the idiom output unchanged (26/26, 46/46, 24/24); no
    hypotheses added.
- **S3d, first pass** (helpers only; the second pass is below)
  ([T3-helper-guards](notes/T3-helper-guards.md)):
  - Iteration helpers (`/ITER`, `/ALL`, `/MAP`, `/UPTO`) get guards from
    the types of the rule's binders (283 helpers). They try guard `T`
    first (`(%TRY-GUARDED-T 20 ev :HELPER)`), so they ask nothing new of
    their callers. FTY lists are now also made for each `X*` that a
    recorded signature names (17 more, `TYPEVAR-LIST` among them).
  - Modes `:guards` 784 → 811 (28 gained, 1 lost:
    `$SUBST_ALL_MEMTYPE`); against S4, 12 of S3c's 63 losses are won back
    and 52 remain. Program mode unchanged. 3.0 tests on the idiom output
    unchanged. No hypotheses added.
  - Certifies in 21 min 30 s against 18 min 6 s for S3c, same run (`4_3`
    716 s against 575 s).
  - Gates pass; today's 3.0 output is byte-identical. The helper order is
    an optional argument of `%TRY-GUARDED-T`, not a new rt macro: a new
    rt name changes today's `package.lsp`.
  - Cross-checked (2026-12-09, T3-helper-guards "Cross-check"):
    `check-helper-guards` in `il2acl2/fty.lisp` derives the helper guard
    types again from the IL binders in every idiom generation and fails
    it on a mismatch; of 434 conjuncts none mismatches (415 agree, 10
    counters, 2 ambiguous, 7 not checked). Four gaps in the compiler's
    recorded types were closed (types left over in grammars and types,
    element variables that did not shadow, type parameters, attempts
    mixed in `crel-partial`); both outputs are byte-identical, gates pass.
- **S3d is done: guard `T` first for every function** (second pass,
  [T3-guard-t-first](notes/T3-guard-t-first.md); user decision 2026-12-09,
  option 2, measured and kept):
  - Every guarded event goes out as `(%TRY-GUARDED-T 20 ev :T-FIRST)`:
    guard `T` first, then its signature or helper guard, then S3c's
    fallback.
  - Modes `:guards` 811 → 887 (76 gained, 0 lost; program mode
    unchanged). Against S4, 127 gained, **0 lost**: all 52 remaining
    losses are back, the `$SUBST_*` clique included. 24 functions are
    verified for the first time (`$CLOS_*`, `$INST_*`, `EXPAND`,
    `HEAPTYPE_SUB` rules).
  - Cost: guards kept in the logic 453 → 118 (S3c's signature guards
    416 → 101). The other guards stay in the text only. Certification
    takes 27 min 59 s against 21 min 17 s for S3d, from scratch in the
    same run (`4_3` 1,047 s against 714 s; `2_3` 62 s against 16 s).
    Recorded for the user, who may still prefer option 3.
  - 3.0 tests on the idiom output unchanged; gates pass; today's 3.0
    output is byte-identical. No hypotheses added.
  - Open, not tried: a prover step limit in place of the 20 s time limit
    on failed attempts would cut the added time.
- **S5 is done: the idiom output passes the official test suite as
  today's does** ([T3-conformance](notes/T3-conformance.md)):
  - `make -C translate spec SPEC=3.0 STYLE=idiom` runs spec-test-3 on the
    idiom output with today's driver, rewritten by `sed` to package `W3S`
    (results in `tests/spec/results-3.0-idiom/`). The driver's
    `REF-KIND` is renamed `GOT-REF-KIND` there: FTY's type `ref` defines a
    macro `REF-KIND` in `W3S`. Today's driver keeps the name, which the
    demo's extractor lists (to settle at T4).
  - Today's output was run right after, as the baseline (this also
    refreshed the main tree's stale `results-3.0`). 257 of 258 scripts
    give identical results command by command; `call_indirect` is cut off
    at the 3,600 s script limit in both runs (after 87 commands on the
    idiom output, 90 on today's), identical up to there. Totals: idiom
    63,935 of 63,946, today 63,937 of 63,949; `assert_return` +
    `assert_trap` outside `gc/` 57,042 / 57,048 against 57,044 / 57,050.
    All counted failures in both are the same six deep recursions out of
    their 900 s CPU budget (`:TIME`).
  - The baseline the plan cited (M4, 60,447 of 61,193) predates M7 and
    the suite fixes. Against the last full 8.7 run (2026-11-16, 64,005 of
    64,018), only `call_indirect` differs: it no longer finishes in
    3,600 s under master.
  - Speed: the idiom output loads in 5.8 s against 2.1 s; once loaded it
    is as fast or faster (`memory_fill` 163 s against 185 s;
    `return_call_indirect` alone 2,124 s against 2,331 s, passing one
    more action within the CPU budget). Full-run CPU 16,408 s against
    12,604 s, only partly explained by loading (about 980 s).
  - The idiom output certified as measured at S3d's second pass (27 min
    59 s from scratch); regenerated at `e422768`, byte-identical.
  - The SBCL `sig11` crash on `call_indirect` under master (T0-master §6)
    recurred in the idiom run.
  - No hypotheses added. Gates: `make -C translate check` passes; the
    translator and both outputs are unchanged.
- **L1 is done: shapes of computed values and function clauses**
  ([T3-shapes](notes/T3-shapes.md)), the first point of T3 "Remove the
  sources of length":
  - The `case-match` pass (`il2acl2/idiom.lisp`) walks every term.
    Computed values are matched by a nested `case-match`, with `!v` for a
    variable bound earlier. Function clauses are a `cond`, a
    `case-match` with a clause per spec clause, or `(car (or …))` where
    a clause has tests after its pattern. Chains of rule results and
    grammar alternatives are a flat `or`. Repeated tests are dropped.
  - Non-blank lines 102,572 → 58,737. The binary instructions part is
    34,976 → 10,296: the decoder's 498 alternatives no longer nest. They
    are still tried in turn.
  - Modes `:guards` 887 → 893, program mode 132 → 103, none lost. The 29
    functions of the binary decoder are now in logic mode.
  - The idiom output starts with a lemma, `%EQUAL-LEN-CONSTANT`
    (`with-len-lemma` in `il2acl2/fty.lisp`), enabled throughout.
    Without it 10 functions lose verified guards (callers of functions
    that became `case-match`es).
  - Certifies in 17 min 32 s (27 min 59 s before).
  - 732 of 784 changed logic-mode bodies are proved equal as terms to the
    old bodies; 52 ran out of 120 s (50 numerics functions with many
    clauses, `GRAM/BINSTR`, `STEP_READ/R-MEMORY.FILL-SUCC`); 65 changed
    functions are in program mode. All are tested, not proved, by the
    official suite.
  - Official suite on the new output: 63,935 of 63,946, S5's totals and
    failure kinds; 257 of 258 scripts identical to today's.
  - 3.0 tests on the idiom output unchanged; gates pass; today's output
    unchanged. No hypotheses added.
- **L2 is done: the check of `Step_read` is derived from its output
  variant** ([T3-derived-check](notes/T3-derived-check.md)):
  - `STEP_READ (config, instr*)` is `(equal (STEP_READ/SPLIT config) (list
    instr*))` in the idiom output. The 103 rule functions of the check
    variant and their 37 helpers go. The idiom config names the relation
    (`:derived-check "Step_read"`); the translator refuses a relation
    whose output variant lacks a rule.
  - Non-blank lines 59,071 → 55,656 (`4_3` 9,795 → 6,380). Certifies in
    10 min 22 s (17 min 32 s; `4_3` 89 s against 517 s). No function that
    stays changes its mode (`:guards` 893 → 852, the 41 that went).
  - Every other form of the output is textually unchanged, so every
    function the drivers run is the same. Official suite: the run was
    stopped by the user after about 40 minutes. 255 of 258 scripts had
    finished, each identical command by command to today's output; 63,862
    of the 63,865 commands that completed pass (3 `:TIME`). `call`,
    `call_indirect` and `return_call_indirect` were still running.
  - **For the user to know: the derived check is not the literal check.**
    28 `Step_read` rules have the premise `otherwise`, which the
    translator reads as the order of the rules. The literal check (in
    today's output too) tries each rule on its own, so it accepts the
    result of an `otherwise` rule where an earlier rule applies: for
    `(REF.I31_NUM 5) (BR_ON_CAST 0 (REF ANY) (REF I31))` today's
    `STEP_READ` accepts both `ref (BR 0)` and `ref`. The derived check
    accepts the first only. Nothing calls the check (generated code,
    drivers, tests, engine), so no result changes, and no test covers it.
    Today's output is not changed.
  - The other four relations with two variants (`Ref_ok`, `Val_ok`,
    `Fieldval_ok`, `Externaddr_ok`) keep both: with subtyping they are
    not functions of their inputs.
  - Rule by rule, 62 of the 103 check rules are proved equal to the check
    derived from their twin; the others differ off well-typed inputs
    (`local.get` tests `VAL-P` of the given result) or ran out of time.
  - 3.0 tests on the idiom output unchanged; gates pass; today's output
    unchanged. No hypotheses added.
- **L4 is done for `Step`, out of order, at the user's request** (the L
  item expected to speed up the test suite;
  [T3-static-measure](notes/T3-static-measure.md)).
  - The four run-time size tests of `Step` (`ctxt-instrs`, `ctxt-label`,
    `ctxt-handler`, `ctxt-frame`) are gone from the idiom output. Three
    go because the `case-match` pattern already says the part is smaller;
    ACL2 checks that by admitting the function. The fourth needs five
    more conjuncts in the leading test of the helper `STEP/SEARCH21`
    (what its caller has established).
  - ACL2 proves the new `Step` equal to the old one on every input
    (`notes/data/T3-static-measure/same.lsp`). The helper differs only on
    arguments its caller never passes.
  - Lines 55,656 → 55,716: twelve lemmas about `%SIZE` at the head of
    `0_1`. Modes unchanged. Certification 10 min 35 s.
  - Official suite: 64,013 of 64,018 commands pass, and for the first
    time every script finishes (today's output: 63,937 of 63,949, 6
    `:TIME`, `call_indirect` killed). 255 scripts are identical to
    today's; `call`, `call_indirect` and `return_call_indirect` differ
    only where today's times out. The run still takes an hour, set by
    `call`. Most scripts gain little (`memory_fill` 163 s → 92 s, `fac`
    2 s → 0.2 s after loading).
  - What costs time now is sequences and memories as lists (`TAKE`,
    `APPEND`, garbage collection), which no L item changes. L5 and L6
    (dispatch) do not show in the profiles, so they were not done for
    speed.
  - 30 size tests remain in other relations (`2_3` 18, `4_1` 7, `2_4` 4,
    `2_1` 1); not measured whether they matter.
- **L3 and L7 are done** ([T3-tidy](notes/T3-tidy.md)), with two more
  changes found by reading the output.
  - 178 of 434 generated helpers had the definition of an earlier one and
    go (1,939 → 1,761 functions). Unused and alias bindings and the
    `IGNORABLE` declarations go; a temporary used once for `(car x)` is
    inlined; the 400 inversion lemmas are plain `DEFTHM`s.
  - Non-blank lines 55,716 → 42,963.
  - Every function was compared with its predecessor after macro
    expansion and beta-reduction, without the prover: 0 failures
    (`notes/data/T3-tidy/same-bodies.lsp`). Modes unchanged. Gates pass.
  - Official suite on the final output: 64,013 of 64,018, the same
    per-script summary as after L4; 255 scripts identical to today's.
  - **For the user to know:** an inversion lemma that fails after a spec
    change now stops certification (before, it was skipped). A shared
    helper keeps the name of its first use (`Step` calls
    `STEP_PURE/MATCH30`).
- **The line and readability report is written**
  ([T3-report](notes/T3-report.md)): the idiom output has 37% of the
  lines of today's (115,762 → 42,788, lines with something other than
  white space) and 1,761 functions against 2,142. Execution and binary
  format are at 26%, syntax at 72%.
- **User decision 2026-12-09: L5 and L6 are cancelled; proceed with T4.**
  The sequence splits were not named and stay open.
- **T4 is done: the idiom output lives alongside today's** (user decision
  2026-12-09, [T4-switch-over](notes/T4-switch-over.md)).
  - Today's output (`W3T`) stays the engine's specification and the
    source of the FTY witnesses. The engine, the demo and the tests are
    not moved. No theorem links the outputs; the suite on both does.
  - `make -C translate check-3.0` now ends with `check-3.0-idiom` (about
    11 minutes more): regenerate, certify, same lines of the 3.0 tests as
    today's output, defun-modes as in `tests/sem-3.0/modes-3.0-idiom.lsp`.
    A wrong modes file fails it (tried).
  - `README.md` has a paragraph on the second output.
- **What is open in this plan:** the sequence splits of T3 (not cancelled,
  not done), and the three open decisions below (constructor names,
  strictness of options, `%RULE` tags). Nothing else is planned.
- **The FTY types are in the parts** (S3b, [T3-fty-guards](notes/T3-fty-guards.md)):
  - Each unit's FTY events are at its IL position in the parts, package
    `W3S`. FTY defines `NAME-P` for the 97 sums, products and records,
    replacing 174 generated functions (157 events). Leaves and aliases keep
    the generated recognizer, followed by its fixtype. `W3SF`,
    `package-fty.lsp` and `syntax.lisp` are gone. `make gen SPEC=3.0
    STYLE=idiom` is one ACL2 run (`il2acl2/run-idiom.lsp`, `fty-idiom`),
    about 11 s, deterministic.
  - The rules are textually unchanged, but call the FTY recognizers. Every
    form of S3's output other than the replaced recognizers is still there
    (`data/T3-fty-guards/forms-diff.txt`), so S3's body check still holds.
  - The 97 FTY-defined recognizers agree with `W3T` on 6,873 values.
  - 31 leaves whose generated recognizer has unverified guards (`U32-P`)
    get a guard-T wrapper `NAME-P/FTY` for their fixtype. Enumerations'
    FTY recognizers are enabled (else 6 parameterized recognizers lose
    their guards). Types named `bit char null state code` get `^R` in their
    FTY names, `:pred` keeps the generated recognizer name.
  - Modes of the idiom output: `:guards` 606 → 786, program mode unchanged
    (132). Of the shared functions, 115 gain verified guards and 2 lose
    them (`$HALFOP`, `$ZEROOP`, step limit). No hypotheses added.
  - The idiom output certifies in 12 min 14 s from scratch (8 min 13 s at
    S3); see the S3c points above.
- **FTY types** (S2, [T3-fty-types](notes/T3-fty-types.md)):
  - `make gen SPEC=3.0 STYLE=idiom` also writes FTY types for all 191
    syntax types (at S2 in `syntax.lisp`, package `W3SF`; since S3b in the
    parts). The generator is `il2acl2/fty.lisp`, moved from the prototype.
  - At S2 the book certified in 110.0 s. Each FTY recognizer agrees with `W3T` on
    6,873 sample values over all 160 types that have one.
  - Since S3b the types are in the parts, not in `syntax.lisp` (above).
    Witnesses still come from today's `W3T` output, which `make gen
    STYLE=idiom` certifies and loads.
  - Names:
    - a type named like an imported symbol gets `^R` (`STATE^R`, `NULL^R`;
      15 types in `W3SF`, 5 in `W3S` since S3b);
    - fields are named by the spec's variables (`il/wasm-3.0.vars.lsp`):
      `BR_TABLE l* l`, `CALL x`;
    - every FTY event has `:xvar SELF`, since FTY reserves `X`;
    - `INSTR-FLAT-KIND` is the family-free kind.
  - The family table is in `config/wasm-3.0-idiom.lsp` (kept out of
    `wasm-3.0.lsp`, whose entries today's header lists). The fragments and
    variables come from the flake's IL build (`il/wasm-<v>.{fragments,vars}.lsp`,
    checked by `make check-il`).
  - Hazard (still true of `package.lsp`, which S3b rewrites): cert.pl does
    not see changes to a package file the portcullis loads; after a change
    to the idiom output's imports, remove its certificates.
  - No hypotheses were added; no equality theorems (user decision).
- **T1 is done**: the type forms are mapped
  ([T1-fty-forms](notes/T1-fty-forms.md)), each FTY recognizer is proved
  equal to the generated one ([T1-fty-equality](notes/T1-fty-equality.md)),
  `instr` is split into the spec's families (user decision 2026-12-08).
- **The FTY prototype** (`translate/idiom/fty/`, not in a gate): a generator
  (`gen/`, run from `translate/` with `acl2 < idiom/fty/gen/run.lsp`) that
  writes `instr`'s `deftypes` and wrapper fixtypes for the 40 types it refers
  to. It uses the translator's names and its compiler (`crec`, `cprems`) for
  the 22 fields FTY cannot type (`num_(numtype)`, …) and the case premises,
  as `:require`; each of those 25 cases gets a witness found by running the
  generated recognizer. Generated recognizers are called through `ec-call`
  (FTY needs guard-verified functions; some are not). The equality theorems
  are not started. `il2acl2/emit.lisp` exposes phase 1's forms and context
  as `phase1-prep`; the 1.0 and 3.0 outputs are byte-identical.
- **Engine gate time** (T0-switch §4): `make -C engine check` takes 21 min,
  nearly all of it one serial chain of books; five theorems take 811 s. Every
  change to the 3.0 output pays it (T3). Decided by the user (2026-12-08):
  noted and left as is; no restructuring or proof tuning in this plan.
- Open observations from T0, not blockers: why small books are slower under
  master, and one SBCL crash under master on `call_indirect`, a spec-test
  script no gate runs (T0-master §4, §6).
- **Local data**: the main tree's `translate/tests/spec/results-3.0/`
  (untracked) is older than `data-3.0/`, so `make -C demo check` fails there
  at `conformance-quick` until the results are regenerated
  (`make -C translate spec SPEC=3.0`; T0-master §5).
- **FTY fits the data**:
  - With `:layout :list`, FTY constructors build exactly the generated
    representation, `(:CONST (:I32) 5)`, `(:NOP)`.
  - FTY's recognizer checks the same things as the generated one (`consp`,
    tag, `true-listp`, `len`, field types).
  - So FTY types need no data change, and the recognizers should be provably
    `equal` to the generated ones.

## Tasks

### T0. Toolchain on ACL2 master

- [x] `acl2-next` package: ACL2 master with FTY certified.
- [x] Certify the whole repository under `acl2-next`: `make all`, `make -C
  translate check-3.0`, `make -C engine check` and `make -C demo check`. Record
  any differences. Done 2026-12-08 ([T0-master](notes/T0-master.md)): all pass,
  with results identical to 8.7, after two fixes: `acl2-next` certifies every
  system book the repository includes, and the demo shim defines
  `ACL2::COERCE` (ACL2 8.8 split it from CL's). Wall time 8.7 / master:
  `make all` 9 / 20 s, `translate check` 64 / 75 s, `check-3.0` 304 / 325 s,
  engine 1195 / 1257 s, demo 69 / 69 s.
- [x] If everything passes, make master the default `acl2` (the MCP server
  and `nix build` included), and drop the separate package. Done 2026-12-08
  ([T0-switch](notes/T0-switch.md)): `packages.acl2` is master `fa78e6b`;
  every gate passes in the dev shell with the results of the `acl2-next` run:
  `nix build` 14 s, `make all` 11 s, `translate check` 69 s, `check-3.0`
  323 s, engine 1291 s, demo 68 s. Certificates made by 8.7 must be removed
  first.
- [x] Commit the `acl2-next` block and `translate/idiom/` (2026-12-08).

### T1. FTY types for the syntax, generated from the IL

- [x] A script that generates `fty::deftypes`/`deftagsum` with `:layout :list`
  from the IL's syntax definitions. It's a prototype of what `il2acl2` will
  emit. Done 2026-12-08 for the group `instr` ([T1-fty-scaling](notes/T1-fty-scaling.md)):
  `translate/idiom/fty/gen`; the types `instr` refers to are wrappers around
  their generated recognizers, not yet FTY types of their own.
- [x] Measure scaling before covering everything. Certify `instr` (hundreds
  of constructors, recursive through blocks) at 1/4, 1/2 and all of its
  constructors, and record the times. Stop and report if growth is worse
  than linear. Done 2026-12-08 ([T1-fty-scaling](notes/T1-fty-scaling.md)):
  `instr` has 116 cases; `deftypes` takes 2.7, 11.6, 26.6 and 64.6 s at 29,
  58, 87 and 116, about n^2.3: worse than linear, so stopped.
- [x] **User decision**: how to go on after the scaling result: accept about 65 s,
  split `instr` into families (measured: T1-fty-scaling §6; recommended, with
  the spec's families), or use FTY only for the smaller types
  (T1-fty-scaling, "Decision for the user"). Decided by the user
  (2026-12-08): option 2. Families from a procedure would be nice; a hand
  (agent) table is acceptable. No flattening case macro.
- [x] Families by procedure: the case heads of each `syntax instr/…` fragment
  scraped from the SpecTec source (as `spec-decls.sh` does for
  declarations), with a short hand table merging small fragments into
  families; the generator checks every non-recursive case is in exactly one
  family. Done 2026-12-08 (T1-fty-scaling §7): `gen/spec-fragments.sh`,
  `gen/fragments.sh`, an 8-line table in `run.lsp`; same output as the hand
  list. T3 moves the scrape into the flake's IL build.
- [x] Map each IL type form to FTY, or record that it doesn't fit:
  - variants;
  - records (contexts, frames);
  - subtypes (`val <: instr`);
  - parameterized types (`num_(nt)`, `binop_(nt)`);
  - lists and options (`valtype*?`);
  - mutual recursion.
  Done 2026-12-08 ([T1-fty-forms](notes/T1-fty-forms.md)): every form maps
  except parameterized types (untyped field + `:require`) and elided
  newtypes (fixtype around the recognizer); records are one-product
  `defflexsum`s; subtypes are inclusion theorems; `list(X)` is unchecked
  against X, so the `typeuse` group isn't recursive in FTY. Shown on the
  `typeuse` group, `moduleinst`/`frame` and `ref`, all certified.
- [x] Prove each FTY recognizer `equal` to its generated one (`instr-p`,
  `val-p`, …), as a theorem the build emits for each type.
  Done 2026-12-08 ([T1-fty-equality](notes/T1-fty-equality.md)): the
  prototype generator writes a `<book>-equal.lisp` per FTY book; all eight
  certify (typeuse group 3.0 s, records 7.3 s, `ref` 2.8 s, full `instr`
  55 s, the spec's families 24 s). Six proof patterns, one per type form,
  in `idiom/fty/support/equal-support.lisp`. Recursive groups induct on
  FTY's clique; large recognizers are opened once by `:expand` (enabling
  them, or `INSTR-FAMILY`, did not finish in 10–40 minutes).

### T2. Rule style

- [x] Rewrite the ten sample rules in FTY style (`instr-case`, accessors,
  `b*` binders). Place them next to the `case-match` versions in
  `translate/idiom/`.
  Done 2026-12-08 for the six that work on instructions (1–4, 8, 10;
  user decision: 5–7 and 9 need the configuration, context and `val` as
  FTY types, T3), in `translate/idiom/fty-style/sample-fty.lisp`
  ([T2-fty-rules](notes/T2-fty-rules.md)). Rule heads are longer (10–15
  lines against 6 for the flat rules; even for 4, 8, 10): a kind test per
  instruction, two levels with families. Guards verified for 1, 3, 4.
- [x] Check each against the generated function: equality under a
  well-typedness hypothesis (`(instr-list-p x)`), or tests in program mode.
  Done 2026-12-08 (`fty-style/sample-fty-check.lisp`, 14.8 s): rule 1 a
  theorem (12 s); rules 2–4 agree on 30,940 test lists (their proofs did
  not finish: >10 min, 120 s limits); 8 and 10 on the sample's cases.
- [x] **User decision**: the style the generator emits (`case-match` patterns,
  FTY accessors, or a mix by rule kind), from the side-by-side.
  Decided 2026-12-08: **the mix**. `case-match` heads over the same data with
  the FTY recognizers as guards; FTY accessors where a rule works on one
  typed value's fields (typing rules on an instruction, functions on
  records). Amended 2026-12-08 (user decision, T3 S4): instructions in
  typing rules keep `case-match` patterns; accessors are for records. Also decided: the new output is validated by the official test
  suite, as today's was ([M4-conformance](../wasm3-translation/notes/M4-conformance.md)),
  not by per-rule equivalence theorems.

### T3. Generator

- [x] Emit the chosen style from `il2acl2`, behind a switch, next to today's
  output, so both can be compared. Done 2026-12-09 (S1–S5 below).
  Stages (each certified and committed on its own):
  - [x] S1. The switch (`:style :idiom` in the target), writing
    `gen/wasm-3.0-idiom/` next to `gen/wasm-3.0/`; today's output unchanged.
    Done 2026-12-08 ([T3-switch](notes/T3-switch.md)): `make gen SPEC=3.0
    STYLE=idiom`, package `W3S`; for now identical to today's output up to
    the package; certifies in 5 min 11 s; gates pass unchanged.
  - [x] S2. FTY types for the whole syntax in one package, from the
    prototype (`idiom/fty/gen`) moved into `il2acl2`: the spec's families for
    `instr`, `LIST` and the `b*` names available, field names from the
    spec's variables, a family-free kind test, basic facts for leaf types,
    one list type per element type.
    Done 2026-12-08 ([T3-fty-types](notes/T3-fty-types.md)):
    `il2acl2/fty.lisp`, package `W3SF`, `gen/wasm-3.0-idiom/syntax.lisp`.
    - Types: 75 sums, 5 products, 17 records, 3 aliases, 60 leaves (57 with
      a basic fact), 55 lists; 31 parameterized types have none.
    - Certification: 8.9 / 17.8 / 110.0 s at 48 / 96 / 191 types. `instr`
      (types 121–141) costs 55.6 s; the cost follows the types' size.
    - Agrees with `W3T` on 6,873 values (160 types), no disagreement.
    - Gates pass; today's 3.0 output unchanged.
  - [x] S3. Rule heads as `case-match` patterns over the same data.
    Done 2026-12-08 ([T3-case-match](notes/T3-case-match.md)):
    `il2acl2/idiom.lisp`, a pass on the compiled events; 749 of 2,141
    functions; non-blank lines 115,751 → 93,749 (execution instructions
    27,356 → 12,450, −54%); 809 of 810 rewritten logic-mode bodies proved
    equal to today's as terms (`DEFTYPE_OK/R0` unfinished, 627 s), 19
    program-mode ones counted; defun-modes unchanged, one guard lost
    (`VEXTBINOP__-P`); idiom output certifies in 8 min 13 s; gates pass,
    today's output unchanged.
  - [x] S3b. The FTY recognizers as the rules' type tests (split from S3):
    the FTY types before the rules, and the package question.
    Done 2026-12-08 ([T3-fty-guards](notes/T3-fty-guards.md)): the types in
    the parts at their IL position, package `W3S`, taking the generated
    recognizers' names (97 types; 174 generated functions replaced); the
    rules unchanged as text call them; the 97 agree with `W3T` on 6,873
    values; modes `:guards` 606 → 786 (115 gained, 2 lost, program mode
    unchanged); certifies in 12 min 14 s (8 min 13 s at S3: real guard
    attempts in `4_3`, 294.5 s); gates pass, today's output unchanged.
  - [x] S3c. `xargs :guard`s on the rules where they verify (split from
    S3b): formals typed from the relations' signatures, with the FTY
    recognizers. Done 2026-12-08 ([T3-rule-guards](notes/T3-rule-guards.md)):
    relation, rule and def functions get their signature's guard (1,189),
    kept where it verifies (414; `%TRY-GUARDED-T` falls back to none); 400
    inversion lemmas (398 proved); modes `:guards` 760 → 784 (87 gained, 63
    lost), program mode unchanged; `Instr_ok` rules 32 → 51; 3.0 tests on
    the idiom output unchanged; certifies in 18 min 11 s (S4 12 min 34 s,
    same run); gates pass, today's output unchanged.
  - [x] S3d. Win back S3c's 63 losses: guards for helpers (iterators,
    searches) and list types where a signature lacks one
    (T3-rule-guards finding 4). First pass done 2026-12-09
    ([T3-helper-guards](notes/T3-helper-guards.md)): 283 helpers get
    guards from the rule's binder types, guard `T` tried first; 17 more
    FTY lists; modes `:guards` 784 → 811 (28 gained, 1 lost); 12 of the
    63 won back, 52 remain; certifies in 21 min 30 s (S3c 18 min 6 s,
    same run); gates pass, today's output unchanged.
  - [x] **User decision**: the remaining 52 losses, 40 of them the
    `$SUBST_*` family, blocked by `list(X)` not checking its elements
    (T3-helper-guards, "Decision for the user"): check `list(X)`'s
    elements, guard `T` first for every function, or accept. Decided
    2026-12-09: **guard `T` first for every function** (option 2),
    measured before it is kept; else accept (option 3).
  - [x] S3d, second pass: guard `T` first for every function. Done
    2026-12-09 ([T3-guard-t-first](notes/T3-guard-t-first.md)): every
    guarded event tries guard `T` first; modes `:guards` 811 → 887 (76
    gained, 0 lost); against S4 127 gained, 0 lost (all 52 back, the
    `$SUBST` clique included); guards kept in the logic 453 → 118;
    certifies in 27 min 59 s (S3d 21 min 17 s, same run); 3.0 tests
    unchanged; gates pass, today's output unchanged.
  - [x] S4. FTY accessors for rules on one typed value's fields (typing
    rules on an instruction, functions on records). Done 2026-12-08 for
    record reads, before S3c (user decision)
    ([T3-fty-accessors](notes/T3-fty-accessors.md)): 753 reads by 67 FTY
    accessors, each with a proved bridge to `%GET-FIELD` under the record's
    type; output equal to S3b's with accessors mapped back; 3.0 tests on the
    idiom output as today's (26/26, 46/46, 24/24); 26 functions lose
    verified guards, program mode unchanged; certifies in 13 min 16 s;
    gates pass, today's output unchanged. Instructions in typing rules:
    dropped, they keep their patterns (user decision 2026-12-08).
  - [x] S5. Certify the new output and run the official test suite on it
    (feeds the test-suite item below). Done 2026-12-09
    ([T3-conformance](notes/T3-conformance.md)): `make spec SPEC=3.0
    STYLE=idiom`; same result as today's output for every command both
    ran (257 of 258 scripts identical, `call_indirect` cut off at the
    script limit in both); idiom 63,935 of 63,946, today 63,937 of 63,949
    in the same session; outside `gc/` 57,042 / 57,048 against 57,044 /
    57,050; the only failures are the same six `:TIME`s; loads 3.8 s
    slower, runs as fast or faster.
- [x] Remove the sources of length listed in `translate/idiom/NOTES.md` (L5 and L6 cancelled).
  Stages (each certified and committed on its own):
  - [x] L1. Shape checks spelled out (use patterns or FTY instead; S3 did
    this for shapes of formals, not yet for computed values or function
    clauses). Done 2026-12-09 ([T3-shapes](notes/T3-shapes.md)): nested
    `case-match` on computed values with `!v`, clauses as `cond` /
    `case-match` / `(car (or …))`, chains as flat `or`; non-blank lines
    102,572 → 58,737; modes `:guards` 887 → 893, program 132 → 103, none
    lost (with a `len` lemma at the head of the output); certifies in
    17 min 32 s (27 min 59 s); 732 of 784 changed logic-mode bodies
    proved equal to the old, 52 out of time, 65 program mode; official
    suite 63,935 of 63,946 as at S5; gates pass, today's output
    unchanged.
  - [x] L2. Two functions per relation (emit the computing one, derive
    the check). Done 2026-12-09
    ([T3-derived-check](notes/T3-derived-check.md)) for `Step_read`, the
    one relation of the five with two variants that is a function of its
    inputs: `STEP_READ` is `(equal (STEP_READ/SPLIT config) (list
    instr*))`, 140 functions go; non-blank lines 59,071 → 55,656;
    certifies in 10 min 22 s (17 min 32 s); modes of the remaining
    functions unchanged; all other forms textually unchanged; the derived
    check differs from the literal one, which ignores `otherwise` (28
    rules); official suite 255 of 258 scripts identical to today's (run stopped by the user; `call`, `call_indirect`, `return_call_indirect` unfinished); gates pass, today's output
    unchanged.
  - [x] L3. A helper per use site (one shared helper per iterator). Done
    2026-12-09 ([T3-tidy](notes/T3-tidy.md)): 178 of 434 helpers had the
    definition of an earlier one and go; the shared helper keeps the name
    of its first use.
  - [x] L4. Termination checked at run time (`%SIZE`) instead of a static
    measure. Done 2026-12-09 for `Step`
    ([T3-static-measure](notes/T3-static-measure.md)): its four run-time
    size tests are gone; ACL2 proves the new `Step` equal to the old one
    on every input; the search helper of `ctxt-instrs` has five more
    conjuncts in its leading test; lines 55,656 → 55,716 (twelve `%SIZE`
    lemmas); modes unchanged; official suite 64,013 of 64,018, every
    script finishes for the first time, 255 scripts identical to today's
    and the other three better only; `memory_fill` 163 s → 92 s; gates
    pass, today's output unchanged. 30 size tests remain in other
    relations (validation, values), not done.
  - [-] L5. Grammar alternatives tried in turn (dispatch on the opcode
    byte). **Cancelled by the user, 2026-12-09.** Since L1 the
    alternatives are a flat `or`, which removed the length (binary
    instructions 34,976 → 10,296 lines, 6,880 after L7); the dispatch
    itself is not done: `GRAM/BINSTR` stays one function of about 6,400
    lines ([T3-report](notes/T3-report.md), finding 3).
  - [-] L6. Rules of a relation tried in turn (dispatch a typing relation
    on the instruction's tag, a `case` with the patterns in each arm; no
    FTY needed; from the S4 decision). **Cancelled by the user,
    2026-12-09**: it removes no lines and changes how the relation is
    admitted ([T3-report](notes/T3-report.md), finding 3).
  - [x] L7. Small repeats. Done 2026-12-09 ([T3-tidy](notes/T3-tidy.md)):
    unused and alias bindings and `IGNORABLE` declarations go. With L3:
    lines 55,716 → 45,543; all 1,939 old functions equal to their
    successors (943 textually, 996 after beta-reduction, checked without
    the prover); modes unchanged; gates pass.
  - [x] L8 (added 2026-12-09, found by reading the output). Inversion
    lemmas as plain `DEFTHM`: each of the 400 sat in a five-line
    `make-event … :or` fallback that never ran. A lemma that fails now
    stops certification ([T3-tidy](notes/T3-tidy.md), finding 4).
  - [x] L9 (added 2026-12-09, found by reading the output). A temporary
    used once for a part of a variable (`(car x)`, `(nth 2 x)`) is written
    where it is used ([T3-tidy](notes/T3-tidy.md), finding 4). With L8:
    lines 45,543 → 42,963; 1,678 functions textually identical, 83 equal
    after beta-reduction, 0 failures; modes unchanged; gates pass.
  - Found and not done ([T3-tidy](notes/T3-tidy.md), finding 6): the
    `(%TRY-GUARDS-T 20 NAME)` line after every event (about 1,500 lines;
    needs a change of a `translate/rt/` macro that today's output and the
    engine load); FTY accessors as `CAR`/`CDR` chains.
- [ ] Sequence splits: compute the split where the syntax allows it (e.g.
  "values are never `BR`"). Checked by the test suite (no search lemma:
  user decision 2026-12-08).
  **Not done and not cancelled** (2026-12-09): the user cancelled the
  other L items and moved on to T4; this item is not an L item, so it
  stays open. 29 `/SEARCH` helpers remain.
- [x] Run the official test suite on the new output (`make spec SPEC=3.0
  STYLE=idiom`) and compare with today's results (since S5, today's
  output in the same session, [T3-conformance](notes/T3-conformance.md):
  63,937 of 63,949; M4-conformance's 60,447 of 61,193 predates M7).
  Replaces per-rule equivalence theorems (user decision 2026-12-08).
  Done 2026-12-09 on the output after L1–L4, L7
  ([T3-tidy](notes/T3-tidy.md), finding 5): 64,013 of 64,018, every
  script finishes; 255 scripts identical to today's, `call`,
  `call_indirect` and `return_call_indirect` differ only where today's
  times out. To be run again after any further change of the output.
- [x] Line count and readability, before and after, per relation family.
  Done 2026-12-09 ([T3-report](notes/T3-report.md)): 115,762 → 42,788
  lines (37%), per family 26% (execution, binary) to 79% (auxiliary).

### T4. Switch-over

- [x] Decide whether the new output replaces `translate/gen/wasm-3.0` or lives
  alongside it. Downstream users are `engine/` (its theorems name the
  generated functions), the demo and the tests.
  **User decision 2026-12-09: alongside**
  ([T4-switch-over](notes/T4-switch-over.md)). Today's output stays the
  engine's specification and the idiom generator's witness source; the
  idiom output is the readable one.
- [x] Move the downstream users over, or keep the equality theorems as the
  bridge between old and new names. Settled by the decision above: the
  engine, the demo and the tests stay on `W3T`, nothing moves. There are
  no equality theorems; the bridge is the official suite on both outputs
  (user decision 2026-12-08). A bridge theorem `w3s::step = w3t::step`
  was offered and not chosen.
- [x] The idiom output in the gates (added 2026-12-09, follows from
  "alongside"). `make -C translate check-3.0` ends with `check-3.0-idiom`:
  regenerate, certify, the 3.0 tests give today's lines
  (`tests/sem-3.0/check-idiom.sh`), defun-modes as in
  `tests/sem-3.0/modes-3.0-idiom.lsp`. The README says what the second
  output is. The official suite stays outside the gate (an hour).

## Open decisions (the user's)

- **Representation details**: whether to rename the mangled constructors
  (`:LABEL_%{%}%`, `:%->_%%`). Renaming is a data change and breaks
  `equal` with today's output.
- **Strictness**: today `$default_` accepts a malformed option
  (`(REF (NULL . junk) ht)`). Checking options strictly is a small,
  deliberate change to the semantics.
- **`%RULE` tags**: keep the rule-name tags the demo's tracer uses, or move
  them elsewhere.
