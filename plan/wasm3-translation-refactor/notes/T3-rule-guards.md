# Guards on the rules from the relations' and defs' signatures

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S3c
  (`xargs :guard`s on the rules where they verify)
- Date: 2026-12-08
- Repo commit: `fa31655` plus the commit that adds this note
- Status: final for the first pass; the losses (finding 4) are a follow-up
  item, S3d

## Summary

Each relation function, rule function and def of the idiom output now gets
a `:guard` from its signature in the IL, built from the FTY recognizers:

```lisp
(%TRY-GUARDED-T 20
  (DEFUN INSTR_OK/R-LOCAL.SET (C^U %A1 %A2)
    (DECLARE (IGNORABLE C^U %A1 %A2))
    (DECLARE (XARGS :GUARD (AND (CONTEXT-P C^U) (INSTR-P %A1) (INSTRTYPE-P %A2))))
    (CASE-MATCH %A1 ((:LOCAL.SET X) ...))))
```

The guard is kept only where it verifies. `%TRY-GUARDED-T`
(`rt/builtins-3.0.lisp`) first admits the function with its guard and
verifies the guard, within the config's time limit (20 s) and the step
limits. If that fails, it admits the function without the guard, with the
alternatives of `%TRY-LOGIC-T`. A guard that is declared but unverified
would gain nothing, and it would block the verification of every caller.

Guard proofs need the types of the fields a `case-match` pattern takes
apart. FTY's recognizers are disabled, so the build now states one
**inversion lemma** per field of each tagged case, as a forward-chaining
rule:

```lisp
(DEFTHM INSTR-VARIABLE-LOCAL.SET-X-TYPE
  (IMPLIES (AND (INSTR-VARIABLE-P X) (EQUAL (CAR X) :LOCAL.SET))
           (LOCALIDX-P/FTY (CAR (CDR X))))
  :RULE-CLASSES ((:FORWARD-CHAINING :TRIGGER-TERMS ((INSTR-VARIABLE-P X))))
  :HINTS (("Goal" :EXPAND ((INSTR-VARIABLE-P X)))))
```

For `instr`, split into families, one more lemma per tag says which
family's recognizer holds (`INSTR-LOCAL.SET-FAMILY`: `(instr-p x)` and tag
`:local.set` give `(instr-variable-p x)`).

Measured:

| | S4 | S3c |
|---|---:|---:|
| functions with a signature guard | 0 | 1,189 (in 1,073 events) |
| of those, guard kept (verified) | – | 414 |
| inversion lemmas | 0 | 400 (398 proved) |
| `:guards` / `:logic` / `:program` | 760 / 1,187 / 132 | 784 / 1,163 / 132 |
| non-blank lines (parts) | 94,349 | 100,820 |
| certification from scratch (`-j 4`) | 12 min 34 s | 18 min 11 s |

- **Modes** (`data/T3-rule-guards/modes.txt`): 150 of the 2,079
  functions change. 87 gain verified guards, all of them functions with a
  signature guard, and 63 lose them (33 with a signature guard, 30
  without). Program mode is unchanged. No function changes defun-mode
  other than between `:guards` and `:logic`.
- **Instruction typing**: verified guards on the 110 `Instr_ok` rules go
  from 32 to 51. Execution rules barely move: `Step_pure` 33 → 32,
  `Step_read` 30 → 30, `Step` 3 → 5. Defs go from 251 to 222
  (finding 4).
- **Tests**: the 3.0 test books run against the idiom output give
  today's results: builtins 26/26, subtyping 46/46, instruction typing
  24/24 (with V8). No guard violation.
- **Gates**: `make check` and `make check-3.0` pass with unchanged results,
  and today's 3.0 output is byte-identical.
- **Hypotheses**: no theorem got a hypothesis to make a proof go through.
  The guards are the relations' and defs' declared types. The inversion
  lemmas state what FTY's recognizer checks.

## How

- **Compiler** (`compile.lisp`, style `:idiom` only): `record-fn-types`
  stores, under the function's name, the IL types of its formals (cx
  `:fn-types`):
  - a def: its parameter types; a parameter whose type names a type
    parameter is left untyped;
  - a relation function and its rule functions: the relation's component
    types in the function's mode. `:check` takes all of them; `:fun`, `:fun2`,
    `:split`, `(:out …)` and `:given` drop the outputs, as `crule` does.
    The first half of a split last component is untyped.

  Today's output does not record anything, and is unchanged.
- **`fty-idiom`** (`fty.lisp`):
  - `guarded-parts` gives each recorded `defun` a `(declare (xargs :guard
    …))` with one conjunct per formal whose type has a recognizer:
    `natp`, `integerp`, `booleanp` and the like for the primitive types; a
    type's fixtype recognizer (the `/FTY` wrapper for the 31 leaves whose
    generated recognizer has unverified guards, since a guard must itself
    be guard-verified); `NAME-LIST-P` or `NAME-OPT-P` where that FTY list
    or option exists. A fuel group's `R/%F` takes its relation's types, and
    its `%FUEL` formal is `natp`. A formal with no recognizer gets no
    conjunct (parameterized types such as `num_(nt)`, `typevar*`, which has
    no list type).
  - `inversion-lemmas` reads each unit's FTY events (`deftagsum`, and the
    direct and family products of `instr`'s `defflexsum`) and writes the
    lemmas after the unit's events. Field recognizers come from a map of
    fixtype names to recognizers over all units (`pred-map`). Each lemma is
    in a `make-event` `:or` with a 200,000-step limit. The two
    `vextbinop` lemmas (`INSTR-VEC-VEXTBINOP-ISHAPE_1-TYPE` and `_2`) run
    out of steps, because opening `INSTR-VEC-P` opens the large
    `:require` of that case, so they are left out.
  - It prints `400 inversion lemmas; 1189 functions with a :guard from
    their signature`.
- **Writer** (`emit.lisp`): an event that declares a `:guard` goes out as
  `(%TRY-GUARDED-T secs ev)`, followed by `%TRY-GUARDS-T` as before (which
  verifies the guard-`T` version when the fallback was taken).
- **`tests/sem/modes-lib.lisp`**: the mode manifest also looks inside
  `%TRY-GUARDED-T`. Without that change it counted only 865 functions.
  Today's outputs have no such form, so their manifests are unchanged.

## Findings

1. **The probe first** (`data/T3-rule-guards/probe.lisp`, on S4's output
   in an ACL2 session): `Instr_ok/local.set` with the signature guard
   failed on `(rationalp (cadr %a1))`. It verified in 0.10 s once one
   forward-chaining lemma said that the `:local.set` field is a
   `localidx`. The same lemma as a rewrite rule did not help, because type
   reasoning does not use rewrite rules. Inversion lemmas generated from
   FTY's own table, 314 of 316 proved in 25 s. Guarded copies of the 110
   `Instr_ok` rules: 51 verified, against 32 today, and the build gives
   the same 51.
2. **Callees decide.** Of the 59 `Instr_ok` rules that do not verify in
   the probe, 57 call a function whose guards are not verified: `EXPAND`,
   `VALTYPE_OK`, `MEMARG_OK`, `INSTRS_OK`, and search helpers such as
   `INSTR_OK/SEARCH57`. So guards only pay where the whole call graph
   below a function has them. The 2 others, `vextract_lane` and
   `vreplace_lane`, fail by themselves.
3. **Kept guards**: 414 of the 1,189 (`data/T3-rule-guards/kept.txt`,
   from `kept-guards.lsp`). The other 775 fell back to no guard. Most of
   those also had unverified guards at S4, where 361 of the 1,189 had
   verified guards.
4. **Losses: a verified callee guard can block a caller.** 63 functions
   that verified at S4 do not. Example: the `$SUBST_*` clique (type
   substitution, 15 functions, `1_2`):
   - Its guarded attempt fails: `%A1`, a `typevar*`, has no list type, so
     it gets no conjunct, and the proof needs more about it.
   - Its fallback, with guard `T`, also fails: it calls `$SUBST_NUMTYPE`
     and `$SUBST_VECTYPE`, whose guards (`numtype-p`, `vectype-p`) now
     verify, on values it cannot prove to be of those types.

   The other losses are helpers without a recorded signature (`…/ITERn`,
   `…/ALLn`, `…/UPTOn`, 30 functions), which now call guarded functions;
   the `$FREE_*` and `$UNROLLRT` defs; and three rules (`Instr_ok/vsplat`,
   its `OUT2` variant, `Step_pure/testop`). Ways back, for S3d:
   - types for the helpers (an iterator's element type, a search's
     bound variables), so that they get guards too;
   - list types for the types that lack one (`typevar*`);
   - or, for a function whose guarded attempt fails, keeping the callers'
     view in mind (not trying the guard on callees whose callers have none).
5. **Time.** Certification takes 18 min 11 s against 12 min 34 s for S4,
   both measured in the same run on a 10-core machine (`-j 4` each). Most
   of the difference is `4_3-execution_instructions`: 582.7 s against
   300.5 s, from failed guarded attempts (each up to 20 s) followed by the
   unguarded alternatives. `1_3` takes 69.4 s against 45.8 s (the
   inversion lemmas of `instr`). `5_3` is unchanged.
6. **Lines.** The parts grow by 6,471 non-blank lines: the 400 lemmas (10
   lines each) and the guards.

## Gates

- `make check` (1.0) passes; the 1.0 output regenerates byte-identical.
- `make check-3.0` passes (5 min 16 s) with the same results: numerics
  8724/8724, SIMD 1008/1008, 480 relaxed; builtins 26/26, subtyping 46/46,
  typing 24/24; 0 stubs; the mode manifest unchanged (`t0-modes-3.0`).
- Today's 3.0 output is byte-identical: the checksum of its 30 files is
  the same before and after `make gen SPEC=3.0`. So the engine check is not
  needed.
- The idiom output is not in a gate. It certifies from scratch.

## Not done

- S3d: win back the 63 losses (finding 4).
- Guards on grammar functions (binary format) and closures: no signature
  is recorded for them.
- Whether `%TRY-GUARDED-T` should try the guarded version with the gz and
  measure alternatives too: it tries only the plain logic version.

## Data

`data/T3-rule-guards/`:

- `probe.lisp`: the probe of finding 1 (inversion lemmas from FTY's table,
  guarded copies of rules).
- `guarded.py`, `guarded.txt`: the 1,189 functions with a signature guard
  (`python3 guarded.py gen/wasm-3.0-idiom`, from `translate/`).
- `kept-guards.lsp`, `kept.txt`: which of them keep it after certification.
- `modes-s4.lsp`, `modes-s3c.lsp`, `modes-diff.py`, `modes.txt`: the
  defun-modes of S4's and S3c's idiom output, function by function, and
  the changes.
- `times.txt`: certification per book, S4 against S3c.

To reproduce, from `translate/` in `nix develop ..`:

1. `make gen SPEC=3.0`, then `make gen SPEC=3.0 STYLE=idiom`;
2. remove `gen/wasm-3.0-idiom/*.cert` (the package changes), then
   `$CERT -j 4 gen/wasm-3.0-idiom/wasm3`;
3. modes as in T3-fty-guards (`data/T3-fty-guards/modes-idiom.lsp`), the
   guarded list with `guarded.py`, then
   `python3 modes-diff.py modes-s4.lsp <new> guarded.txt`;
4. from `tests/sem-3.0/`: `acl2 < ../../../plan/wasm3-translation-refactor/notes/data/T3-rule-guards/kept-guards.lsp`;
5. the tests: as in T3-fty-accessors (`sem-tests/run.sh`).
