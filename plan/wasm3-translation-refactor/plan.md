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
> **Status: in progress, T3 S3b next** (written 2026-12-08, at `8edba9a` plus the S3 commit). Per-session
> procedure: [step.md](step.md). Notes: [notes/](notes/README.md). Prompts
> behind this plan: [seed.md](seed.md).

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
- **Next action: T3 S3b, the FTY recognizers as guards** in the idiom
  output's rules, where they verify (the rest of the S3 item). S3 itself,
  rule heads as `case-match` patterns, is done ([T3-case-match](notes/T3-case-match.md)):
  - `il2acl2/idiom.lisp`, a pass on the compiled events (style `:idiom`
    only): each function whose body is one chain of tests and bindings gets
    its shape tests on its formals as `case-match` patterns; other tests and
    bindings are deferred after the match, in order. Repeated variables,
    `!v` across formals, formals renamed to the spec's names (`C^U`).
  - 749 of 2,141 functions; non-blank lines 115,751 → 93,749, execution
    instructions 27,356 → 12,450. `Step_pure/select-true`, `binop-val`,
    `br_table-lt`, `Step/local.set`, `Instr_ok/local.set` come out as in
    `translate/idiom/sample.lisp`.
  - Check (`notes/data/T3-case-match/body-equal.lsp`, by hand): 809 of 810
    rewritten logic-mode bodies proved equal to today's as terms, callees
    uninterpreted; `DEFTYPE_OK/R0` unfinished (627 s, in subsumption); 19
    program-mode ones left to the test suite (S5).
  - Defun-modes unchanged; `VEXTBINOP__-P` loses verified guards (the
    generated attempt has no `len` lemma). No hypotheses added.
  - Left alone: SpecTec functions with several clauses, recognizers with
    `OR`, shapes of computed values (no `b*` + `case-match` inside bodies
    yet), temporaries with no spec name (91 pattern lines).
  - The idiom output certifies in 8 min 13 s from scratch (`-j 4`).
- **FTY types** (S2, [T3-fty-types](notes/T3-fty-types.md)):
  - `make gen SPEC=3.0 STYLE=idiom` also writes FTY types for all 191
    syntax types: `gen/wasm-3.0-idiom/syntax.lisp`, package `W3SF`, after
    the idiom book `wasm3`. The generator is `il2acl2/fty.lisp`, moved from
    the prototype.
  - The book certifies in 110.0 s. Each FTY recognizer agrees with `W3T` on
    6,873 sample values over all 160 types that have one.
  - The rules still call the generated `W3S` recognizers. S3b makes them
    use the FTY types. Then the types must come before the rules, which is
    why witnesses come from today's `W3T` output (`make fty` certifies and
    loads it), not from the idiom output.
  - Names:
    - a type named like an imported symbol gets `^R` (`STATE^R`, `NULL^R`,
      15 types);
    - fields are named by the spec's variables (`il/wasm-3.0.vars.lsp`):
      `BR_TABLE l* l`, `CALL x`;
    - every FTY event has `:xvar SELF`, since FTY reserves `X`;
    - `INSTR-FLAT-KIND` is the family-free kind.
  - The family table is in `config/wasm-3.0-idiom.lsp` (kept out of
    `wasm-3.0.lsp`, whose entries today's header lists). The fragments and
    variables come from the flake's IL build (`il/wasm-<v>.{fragments,vars}.lsp`,
    checked by `make check-il`).
  - Hazard: cert.pl does not see changes to `package-fty.lsp`; after a change
    to the FTY package, remove the idiom output's certificates.
  - No hypotheses were added; no equality theorems (user decision).
  - To start S3b:
    - Run `make gen SPEC=3.0` (or `check-3.0`) first: `make gen SPEC=3.0
      STYLE=idiom` needs today's output for the witnesses.
    - The main design point is the order. `syntax.lisp` includes the whole
      idiom book. Its 89 calls to generated functions (leaf recognizers,
      and the helpers and `$` functions in `:require`s) are defined in six
      parts: `0_1-aux_vars`, `1_1`–`1_3` (syntax), `3_0-numerics_relaxed`
      (`relaxed2`, `relaxed4`) and `5_1-binary_values` (`castop`, `code`,
      `memidxop`, `nopt`, `startopt`). Rules sit between those parts. So
      for rules to use the types, the FTY events must go into the parts at
      their IL position (or the types split by part), not stay one book
      after `wasm3`.
    - Package: the rules are in `W3S` and the types in `W3SF`. Either `W3S`
      imports the FTY names, or the generated recognizers go and the types
      take their names.
    - "Guards" here: the rules' type tests (`VAL-P`, `NUM_-P`, …) call the
      FTY recognizers, and `xargs :guard`s where they verify (T2 decision:
      "`case-match` heads over the same data with the FTY recognizers as
      guards"). The pass of S3 runs after compilation, so the recognizer
      calls can be renamed there or in the compiler.
    - Target style: `translate/idiom/sample.lisp` (the `case-match` rules)
      and [T2-fty-rules](notes/T2-fty-rules.md).
    - Gates: `make check`, `check-3.0`, with today's 3.0 output unchanged.
      The idiom output is not in a gate: certify it with `cert.pl
      gen/wasm-3.0-idiom/syntax` (about 8 min from scratch), and rerun the
      body check of S3 if the pass changes.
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
  records). Also decided: the new output is validated by the official test
  suite, as today's was ([M4-conformance](../wasm3-translation/notes/M4-conformance.md)),
  not by per-rule equivalence theorems.

### T3. Generator

- [ ] Emit the chosen style from `il2acl2`, behind a switch, next to today's
  output, so both can be compared.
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
  - [ ] S3b. The FTY recognizers as guards where they verify (split from
    S3): the FTY types before the rules (in the parts at their IL position,
    or split by part), and the package question (`W3S` imports the FTY
    names, or the types take the generated recognizers' names).
  - [ ] S4. FTY accessors for rules on one typed value's fields (typing
    rules on an instruction, functions on records).
  - [ ] S5. Certify the new output and run the official test suite on it
    (feeds the test-suite item below).
- [ ] Remove the sources of length listed in `translate/idiom/NOTES.md`:
  - shape checks spelled out (use patterns or FTY instead; S3 did this for
    shapes of formals, not yet for computed values or function clauses);
  - two functions per relation (emit the computing one, derive the check);
  - a helper per use site (one shared helper per iterator);
  - termination checked at run time (`%SIZE`) instead of a static measure;
  - grammar alternatives tried in turn (dispatch on the opcode byte);
  - small repeats.
- [ ] Sequence splits: compute the split where the syntax allows it (e.g.
  "values are never `BR`"). Checked by the test suite (no search lemma:
  user decision 2026-12-08).
- [ ] Run the official test suite on the new output (`make spec SPEC=3.0`)
  and compare with today's results (M4-conformance: 60,447 of 61,193).
  Replaces per-rule equivalence theorems (user decision 2026-12-08).
- [ ] Line count and readability, before and after, per relation family.

### T4. Switch-over

- [ ] Decide whether the new output replaces `translate/gen/wasm-3.0` or lives
  alongside it. Downstream users are `engine/` (its theorems name the
  generated functions), the demo and the tests.
- [ ] Move the downstream users over, or keep the equality theorems as the
  bridge between old and new names.

## Open decisions (the user's)

- **Representation details**: whether to rename the mangled constructors
  (`:LABEL_%{%}%`, `:%->_%%`). Renaming is a data change and breaks
  `equal` with today's output.
- **Strictness**: today `$default_` accepts a malformed option
  (`(REF (NULL . junk) ht)`). Checking options strictly is a small,
  deliberate change to the semantics.
- **`%RULE` tags**: keep the rule-name tags the demo's tracer uses, or move
  them elsewhere.
