# The FTY types in the parts: the rules call the FTY recognizers

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S3b
  (the FTY recognizers as the rules' type tests). The `xargs :guard`s on
  the rules are split off as S3c.
- Date: 2026-12-08
- Repo commit: `0b16b63` plus the commit that adds this note
- Status: final

## Summary

The FTY types of the idiom output no longer sit in a book of their own
(`syntax.lisp`, package `W3SF`) after the rules. Each unit (a syntax
definition or a recursive group) is now spliced into the part at its IL
position, in the package of the generated code (`W3S`), and takes over the
generated recognizer's name. The rules are unchanged as text, but their
type tests (`VAL-P`, `NUMTYPE-P`, `STATE-P`, …) now call the FTY
recognizers.

- Sums, products and records: FTY defines `NAME-P`, and the generated
  recognizer and its helpers are dropped. That is 97 types, and 174
  generated functions in 157 events.
- Leaves and aliases: the generated recognizer stays, and its fixtype
  follows it.
- `W3SF`, `package-fty.lsp` and `syntax.lisp` are gone. `make gen SPEC=3.0
  STYLE=idiom` is now one ACL2 run (`il2acl2/run-idiom.lsp`).
- **Check, by sample.** The 97 recognizers FTY now defines agree with
  today's (`W3T`) on 6,873 sample values over 160 types, with no
  disagreement.
- **Check, by form.** Apart from the replaced recognizers, every form of
  the S3 output is still there, character for character up to whitespace.
  The new forms are the FTY events, the guard-eagerness switches and one
  moved recognizer (`RESULTTYPE-P`). So S3's body check still holds for
  every rule.
- **Defun-modes.** None changes. Of the 1,967 functions in both outputs,
  115 gain verified guards and 2 lose them (finding 3).
- **Certification.** The idiom output certifies in 12 min 14 s from
  scratch, against 8 min 13 s at S3. A last run, after a header fix that
  only changed blank lines, took 12 min 36 s. Nearly all of the increase is failed
  guard attempts that are now really tried (finding 4).
- **Gates.** `make check` and `make check-3.0` pass with unchanged results,
  and today's 3.0 output is byte-identical.
- No hypotheses added; no equality theorems in the build (user decision
  2026-12-08).

## Design

The plan left two questions open, neither marked as a user decision:

1. **Where the types go.** They go into the parts, at the unit's IL
   position. Splitting the types by part would not do: within a part, a
   type's `:require` calls generated functions defined earlier in that
   part (`NUM_-P`), and generated functions defined later call the type's
   recognizer.
2. **Which package.** The types take the generated recognizers' names in
   `W3S`. The other option, `W3S` importing the FTY names, would have
   clashed with the generated recognizers of the same names, which would
   then have had to go anyway. With one package, the rules need no rewrite
   and print without package prefixes.

How the run works:

- `run-idiom.lsp` runs the main phase 1 (compile, the `case-match` pass of
  S3), then `fty-idiom` (`il2acl2/fty.lisp`), then phase 2 (write).
- `fty-idiom` does the following:
  - It builds each unit's FTY events as S2 did. Witnesses still come from
    today's certified output, `W3T`, which the run includes.
  - It drops the generated recognizer of every sum, product and record,
    with its `NAME-P/ITERn` helpers. A recursive group's other members stay
    as their own event: `RESULTTYPE-P`, a leaf in the `typeuse` group.
  - It places the unit's events after the last event that defines one of
    its recognizers.
  - It writes `package.lsp` again. The package imports ACL2's exports and
    the standard names (`B*`, `DEFINE`, …). It leaves out every name the
    generated code or the types define or bind, and every name FTY may
    derive from a type name.
  - It fails if any of these holds: a dropped helper is still called; a
    name is defined both by the types and by the generated code; a unit
    has no place; a kept name (`LIST`, `STATE`, …) would be lost.
- The writer emits a unit as it is, between `(set-verify-guards-eagerness
  1)` and `0`, because FTY needs its functions guard-verified. Adjacent
  units are merged. The first part includes `centaur/fty/top`, before the
  runtime, so that the last include of each part is still the part before
  it, as `tests/sem/modes-lib` expects.
- Names:
  - In `W3S` only four type names clash with an import: `bit`, `char`,
    `null` and `state`. With `code` (whose derived names would hide
    `CODE-CHAR`), these five types get `^R` in their FTY names
    (`STATE^R-FIX`). Their recognizers keep the generated names through
    `:pred` (`(deftagsum null^r … :pred null-p)`).
  - `local`, `table`, `type` and `zero` need no `^R`, because `W3S`
    already leaves those names out.

## Findings

1. **31 leaf recognizers have unverified guards** today, such as `U32-P`
   (through `UN-P`), `IDX-P`, `EXPR-P` and `RESULTTYPE-P`. FTY needs a
   guard-verified recognizer. For these leaves the fixtype's recognizer is
   `NAME-P/FTY`, which calls `NAME-P` through `EC-CALL` (disabled). Which
   leaves need it is decided from today's twin at generation time. The
   other 29 leaves use the generated recognizer directly.
2. **FTY's recognizers are disabled; the generated ones were enabled.** On
   the first run, 6 parameterized recognizers lost verified guards
   (`UNOP_-P`, `LOADOP_-P`, `STOREOP_-P`, `VBINOP_-P`, `VEXTTERNOP__-P`,
   `VEXTUNOP__-P`).
   - The cause: their guard proofs need the cases of `INN-P`, for
     `$SIZENN`'s guard.
   - Verified by hand: `UNOP_-P`'s guards verify in 0.09 s with `INN-P` and
     `FNN-P` enabled, and `LOADOP_-P`'s in 0.07 s.
   - Fix: the recognizer of every enumeration (a sum whose cases have no
     fields; 25 of them) is enabled after its type, as the generated one
     was. Larger sums stay disabled (T1: enabling `INSTR-P` costs minutes).
3. **Modes, with that fix** (`data/T3-fty-guards/modes.txt`):

   | | S3 | S3b |
   |---|---:|---:|
   | functions | 2,141 | 2,079 |
   | `:guards` | 606 | 786 |
   | `:logic` | 1,403 | 1,161 |
   | `:program` | 132 | 132 |

   - Of the 1,967 functions in both, 117 change: 115 gain verified guards
     (`$SUBST_ALL_VALTYPE`, `$CLOS_DEFTYPE`, `$INST_REFTYPE`, …) and 2 lose
     them (`$HALFOP` and `$ZEROOP`).
   - The 115 gain because their callees, generated recognizers such as
     `VALTYPE-P` in the `typeuse` group, had unverified guards and are now
     guard-verified FTY recognizers.
   - `$HALFOP` and `$ZEROOP` run out of their attempt's 100,000 prover steps
     (1.6 s): with `JNN-P` and `FNN-P` enabled the case split is larger.
   - Program mode is unchanged.
   - Of the 112 new functions (FTY's fixing functions, leaf wrappers, `:require`
     helpers), 111 have verified guards. The other is `FRAME-FTY/ITER1`,
     which declares no guard, so eagerness 1 leaves it unverified. It is
     called through `EC-CALL`.
4. **Certification is slower: 12 min 14 s against 8 min 13 s.**
   - Nearly all of the increase is in `4_3-execution_instructions`: 294.5 s
     against 39.6 s at S3, and 168.7 s on the first run, before the
     enumerations were enabled.
   - The time goes into failed guard attempts on `Step_read` rules:
     - `memory.copy-le` 79.6 s;
     - `table.copy-le` 49.5 s;
     - `table.copy-gt` 21.9 s;
     - `table.fill-succ`, `memory.fill-succ` 20.0 s each;
     - two attempts on the `Step/search21` group, 22.2 and 21.4 s.
   - Before S3b those attempts stopped at once, because a callee's guards
     were not verified. Now they are real proofs, and they overrun the
     config's 20 s limit (`%TRY-GUARDS-T 20`).
   - `4_4` (62.8 s) and `5_4` (62.7 s) are also slower than at S3.
   - This is a cost of the change, not a failure. Rule guards (S3c) or a
     step limit in place of the time limit would address it.
5. **Lines.** Non-blank lines in the parts went from 93,749 to 93,820. The
   types are now in the parts, and `syntax.lisp` (4,365 lines) is gone
   (`data/T3-fty-guards/nonblank.txt`). The syntax parts grow (`1_1`
   883 → 1,313) or shrink (`1_2` 3,586 → 3,129, `4_0` 1,503 → 1,379), as
   FTY events replace generated recognizers.
6. **Determinism.** Two runs of `make gen SPEC=3.0 STYLE=idiom` write
   byte-identical files (checked by hand). The run takes about 11 s.

## Gates

- `make check` (1.0) passes. The 1.0 output regenerates unchanged; a first
  attempt failed `check-gen` on an empty header line that the writer
  emitted for every style, and that was fixed.
- `make check-3.0` passes (5 min 12 s) with the same results:
  - numerics 8724/8724, SIMD 1008/1008, 480 relaxed;
  - builtins 26/26, subtyping 46/46, typing 24/24;
  - 0 stubs; the mode manifest unchanged.
- Today's 3.0 output is byte-identical (checksums of all 30 files before and
  after), so the engine check is not needed.
- The idiom output is not in a gate. It certifies from scratch.

## Not done

- **S3c: `xargs :guard`s on the rules** from the relations' input types
  (`(instr-list-p %a0)`, `(context-p c^u)`), where they verify. This needs
  the relations' signatures from the IL, and guard proofs over disabled FTY
  recognizers. It may also bring back the time finding 4 loses.
- Subtype inclusion theorems (`storagetype-p` from `valtype-p`), still
  open from S2.

## Data

`data/T3-fty-guards/`:

- `compare.lsp`, `compare-results.txt`: each recognizer of the idiom output
  against today's, per type, labelled `:fty-type` or `:generated-recognizer`.
- `forms-diff.py`, `forms-diff.txt`: the forms only in S3's output and only
  in S3b's, per part, as text up to whitespace.
- `modes-idiom.lsp`, `modes.txt`: the defun-modes of the idiom output, and
  the functions that changed or went.
- `times.txt`: certification per book.
- `nonblank.txt`: non-blank lines per part.

To reproduce, from `translate/` in `nix develop ..`:

1. `make gen SPEC=3.0`, then `make gen SPEC=3.0 STYLE=idiom`;
2. `$CERT gen/wasm-3.0-idiom/wasm3`;
3. `acl2 < ../plan/wasm3-translation-refactor/notes/data/T3-fty-guards/compare.lsp`;
4. for the modes: from `tests/sem-3.0/`, `{ echo '(assign modes-out "out.lsp")'; cat ../../../plan/wasm3-translation-refactor/notes/data/T3-fty-guards/modes-idiom.lsp; } | acl2`;
5. for the forms: generate S3's parts at `0b16b63` with `run.lsp` and the
   idiom target, then `python3 forms-diff.py <S3 dir> gen/wasm-3.0-idiom`.
