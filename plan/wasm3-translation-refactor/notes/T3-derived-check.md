# One function per relation: the check of `Step_read` derived

- Feeds plan item: T3, "Remove the sources of length", second point (two
  functions per relation: emit the computing one, derive the check),
  stage L2
- Date: 2026-12-09
- Repo commit: `ce2c0ed` plus the commit that adds this note
- Status: final

## Summary

Five relations of the 3.0 output have two variants: a check `R(inputs,
output)` and an output variant `R/SPLIT(inputs)`, each with one function
per rule. For one of them, `Step_read`, the check is now defined from the
output variant in the idiom output. For the other four it can't be
(finding 2). Today's output is unchanged.

```lisp
(DEFUN STEP_READ (%A0 %A1)
  (DECLARE (XARGS :GUARD (AND (CONFIG-P %A0) (INSTR-LIST-P %A1))))
  (EQUAL (STEP_READ/SPLIT %A0) (LIST %A1)))
```

- 140 functions go: the 103 rule functions `STEP_READ/R-…` of the check
  variant and their 37 helpers. `STEP_READ/SPLIT` and its functions are
  unchanged, as is every other form of the output
  (`data/T3-derived-check/forms-diff.txt`).
- Non-blank lines: 59,071 → 55,656; execution instructions (`4_3`) 9,795
  → 6,380. (L1's note gives 58,737 for the output before this change;
  the committed translator's output, generated again, has 59,071.)
- **The derived check is not the literal check** (finding 1). 28 rules of
  `Step_read` have the premise `otherwise`. The translator reads it as
  the order of the rules, which only the output variant has. The literal
  check tries each rule on its own, so it accepts the result of an
  `otherwise` rule where an earlier rule applies. The derived check
  accepts the result of the first applicable rule only, which is what the
  spec says.
- Nothing calls `STEP_READ` (the check): not the generated code, the
  drivers, the tests or the engine. So the official test suite does not
  exercise it, before or after.
- The relation is named in the idiom config (`:derived-check
  "Step_read"`, with the reason); the translator refuses the entry unless
  the output variant has every rule.
- Certification from scratch: 10 min 22 s, against 17 min 32 s (L1).
  `4_3` takes 89 s against 517 s: most of its time went into guard
  attempts on the check rules.
- Defun-modes: no function that stays changes its mode. The 140 that go
  were 41 `:guards` and 99 `:logic`, so the totals are `:guards` 893 →
  852, `:logic` 1,083 → 984, program mode 103.
- 3.0 tests on the idiom output: builtins 26/26, subtyping 46/46, typing
  24/24, as before. Official test suite: the run was
  stopped by the user after about 40 minutes. 255 of 258 scripts had
  finished, each identical command by command to today's output; 63,862
  of the 63,865 commands that completed pass (3 `:TIME`). `call`,
  `call_indirect` and `return_call_indirect` were still running.
- Gates: `make check` and `make check-3.0` pass with unchanged results;
  today's 3.0 output is byte-identical, so the engine check is not
  needed.
- No hypotheses added.

## What the translator does

`config/wasm-3.0-idiom.lsp` has `(:derived-check "Step_read" :reason …)`.
`derive-checks` (`il2acl2/fty.lisp`, at the start of `fty-idiom`) does,
for each such relation `R`:

- takes out `R` and every function named `R/…` other than `R/SPLIT` and
  `R/SPLIT/…`;
- puts `(defun R (in … out) (equal (R/SPLIT in …) (list out)))` after the
  event that defines `R/SPLIT`. The formals are the old ones, so the
  function keeps its guard from the relation's signature.

It fails the generation when:

- `R` or `R/SPLIT` is missing, or `R/SPLIT` doesn't take `R`'s formals
  but the last;
- a rule function `R/R-x` has no twin `R/SPLIT/R-x` (the output variant
  dropped a rule, so it is not the whole relation);
- a function that stays calls one that goes;
- something calls `R` before its new place.

The header of the idiom output's top book lists the derived checks.
Nothing changes without the entry, so today's output and its header are
the same.

## Findings

1. **The literal check of `Step_read` ignores `otherwise`.**
   The IL marks 28 of `Step_read`'s rules (and 7 of `Step_pure`'s) with
   the premise `otherwise` (`else`): the rule applies when no earlier
   rule of its group does. `cprem` compiles the premise to nothing
   (`((atom-is pr "ELSE") (mv nil env cx))`): the functions try the rules
   in order and take the first, which gives `otherwise` its meaning in a
   function that computes the result. The check variant is an `OR` over
   the rules with the result given, so there the premise is lost.

   Example (`data/T3-derived-check/otherwise.lsp`), on a configuration
   that satisfies `CONFIG-P`, with an empty store:

   ```
   (REF.I31_NUM 5) (BR_ON_CAST 0 (REF ANY) (REF I31))
   ```

   The cast succeeds, so the step is `(REF.I31_NUM 5) (BR 0)`
   (`br_on_cast-succeed`), and `STEP_READ/SPLIT` computes it in both
   outputs. Today's `STEP_READ` accepts that result and also
   `(REF.I31_NUM 5)`, the result of `br_on_cast-fail`, whose only
   premise is `otherwise`:

   ```
   OTHERWISE well-formed (T T)
   OTHERWISE computed today (((:REF.I31_NUM 5) (:BR 0))) idiom (((:REF.I31_NUM 5) (:BR 0)))
   OTHERWISE check of the first rule's result: today T idiom T
   OTHERWISE check of the otherwise rule's result: today T idiom NIL
   ```

   The rules concerned: `br_on_cast-fail`, `br_on_cast_fail-fail`,
   `throw_ref-handler-next`, `ref.test-false`, `ref.cast-fail`, and the
   `-zero`, `-succ`, `-le`, `-gt` rules of `table.fill`, `table.copy`,
   `table.init`, `memory.fill`, `memory.copy`, `memory.init`,
   `array.fill`, `array.copy`, `array.init_elem`, `array.init_data`
   (after their `-oob` rules). For those the literal check accepts, for
   instance, the empty result of `memory.fill-zero` on a fill of length 0
   that is out of bounds, where the step is a trap.

   This is a property of today's output too (`W3T::STEP_READ`). It has no
   effect there on execution: nothing calls the check. `Step_pure`, which
   has `otherwise` rules as well, is compiled as a function only.

2. **The other four relations with two variants keep both.** `Ref_ok`,
   `Val_ok`, `Fieldval_ok` and `Externaddr_ok` are not functions of
   their inputs: `Ref_ok/sub` and `Externaddr_ok/sub` give a value every
   supertype of its type, and `Val_ok` and `Fieldval_ok` go through
   `Ref_ok`. Their output variants leave the `sub` rule out (the header's
   "Rules dropped from the R/SPLIT variants") and give the one type the
   other rules give. For these `(equal out (car (split in)))` is not the
   relation, and the generated code calls both variants (`REF_OK` 11
   times, `REF_OK/SPLIT` twice). The translator's check on twins refuses
   `Ref_ok` and `Externaddr_ok`; `Val_ok` and `Fieldval_ok` would pass
   it, which is why the entry is a config decision with a reason and not
   inferred.
   The kept output variants `INSTR_OK/OUT2` (100 functions, for the
   hand-written sequencer), `EVAL_EXPR/OUT23` and `EXPORT_OK/OUT23` are
   not second variants of a check that could be derived: `Instr_ok`'s
   leaves rules out, and the other two are the only variant.

3. **Why `Step_read` has two variants at all.** Its rules compile in the
   mode `:fun` (one function that computes the result, as `Step_pure` and
   `Step`). The compiler then makes it `:multi` because it calls a
   `:multi` relation, `Ref_ok` (`crel-form-1`: so that callers who know
   the output can use the check variant, which matters for typing
   relations). No caller of `Step_read` knows its output.

4. **Rule by rule, the two variants mostly say the same.**
   Before the change, each check rule function was compared with the
   check derived from its twin, `(equal (R/R-x in out) (if (equal
   (R/SPLIT/R-x in) (list out)) '(t) nil))`, as a theorem for all
   inputs, the two functions opened and every other function
   uninterpreted (`data/T3-derived-check/derive.lsp`, 20 s and 200,000
   steps each). For `Step_read` 62 of 103 are proved, 15 of the 28
   `otherwise` rules among them. So a rule on its own says the same in
   both variants; what the literal check loses is the order.
   Of the 41 not proved, 15 attempts (over all 121 pairs) hit a limit.
   The others differ on inputs that are not well-typed, or call helpers
   with different names in the two variants. `local.get` is the example:
   the check tests `(VAL-P VAL)` and `(EQUAL ($LOCAL Z X) (LIST VAL))`,
   the output variant takes the first element of `($LOCAL Z X)` whatever
   follows it and does not test its type. Where `$local` gives an option
   of a value they agree, but that is a fact about `$local` the theorem
   does not have.
   For the other relations 8 of 18 rule pairs are proved (their rules
   agree too; it is the `sub` rule that the output variant lacks).

## Measured

### Forms (`forms-diff.py`, `forms-diff.txt`)

The top-level forms of the output before (the committed translator at
`ce2c0ed`, generated again) and after, compared as text:

| | Forms |
|---|---:|
| before | 4,958 |
| after | 4,678 |
| only before | 281 |
| only after | 1 |

The 281 are the 140 function events of the check variant, their 140
`%TRY-GUARDS-T` events and the old `STEP_READ`. All have names
`STEP_READ` or `STEP_READ/…` outside `STEP_READ/SPLIT`. The one new form
is the derived `STEP_READ`. `package.lsp` is identical. So every function
the drivers run has the definition it had, and L1's body check needs no
rerun.

### Lines

Non-blank lines of the parts (`grep -c .`): 59,071 → 55,656. Only `4_3`
changes, 9,795 → 6,380.

### Defun-modes (`modes-derived.lsp`, `modes-vs-shapes.txt`)

Against `T3-shapes/modes-shapes.lsp`: 1,939 functions in both, 0 changed;
140 only before (41 `:guards`, 99 `:logic`). `STEP_READ` keeps verified
guards.

### Certification (`times.txt`)

From scratch, `-j 4`: 10 min 22 s (the rule-by-rule experiment was
running on the same machine for the first half). `4_3` 89.0 s against
517.1 s at L1; the other books as at L1 (`5_3` 41.7 s, `5_4` 100.0 s).

### Rule by rule (`derive.lsp`, `derive-results.txt`)

121 pairs of rule functions in the five relations, on the output before
the change: 70 proved equal to the derived form (`Step_read` 62 of 103,
the others 8 of 18); 15 attempts hit the time or step limit.

### The other relations

With the entry changed to each of the other four (generated into a
scratch directory): `Ref_ok` and `Externaddr_ok` are refused ("rules the
output variant drops: REF_OK/R-SUB", "EXTERNADDR_OK/R-SUB"); `Val_ok` (3
functions) and `Fieldval_ok` (2) are accepted by the translator, and
would be wrong (finding 2).

### Tests and gates

- 3.0 test books on the idiom output
  (`data/T3-fty-accessors/sem-tests/run.sh`): builtins 26/26, subtyping
  46/46, instruction typing 24/24.
- Official test suite: `make spec SPEC=3.0 STYLE=idiom`, 8 sessions,
  stopped by the user after about 40 minutes (the executed functions are
  textually unchanged, above). 255 of 258 scripts finished, all with
  exit status 0 and all identical command by command to today's results
  of S5 (`compare.sh`). 63,862 of the 63,865 commands that completed
  pass; the 3 failures are `:TIME`. `call`, `call_indirect` and
  `return_call_indirect` were running, each in or past one of the known
  deep recursions (`:TIME` in today's run); every command they completed
  (40, 84 and 47) has today's result (`compare.txt`). There are no
  totals for this run.
- `make check` passes. `make check-3.0` passes (5 min 21 s): 26/26,
  8724/8724, 1008/1008, 480/480, 46/46, 24/24, stubs 0. Today's 3.0
  output is byte-identical before and after (checksum of every file),
  and `modes-3.0.lsp` is unchanged.

## Not done

- No theorem relates the derived check to the literal one: they differ
  (finding 1), and the literal one is no longer in the idiom output.
- `otherwise` in today's check variant is not changed (today's output is
  not touched by this plan).
- The engine's theorems name `w3t::step_read/split/r-…` rule functions
  only, never the check variant (T4).

## Data

`data/T3-derived-check/`:

- `otherwise.lsp`: finding 1's example, today's output and the idiom
  output side by side.
- `derive.lsp`: the rule-by-rule comparison (run on the output before the
  change: it needs both variants); `derive-results.txt`: its counts and
  the rules proved and not proved.
- `forms-diff.py`, `forms-diff.txt`: the forms of the output before and
  after.
- `modes-derived.lsp`: the defun-modes of the new output;
  `modes-vs-shapes.txt` compares them with `T3-shapes/modes-shapes.lsp`.
- `times.txt`: certification per book.
- `compare.txt`: the official test suite on the new output against
  today's results, with the state of the three scripts that were
  stopped.

To reproduce, from `translate/` in `nix develop ..`:

1. the output before: with the translator of `ce2c0ed`, `make gen
   SPEC=3.0 STYLE=idiom GEN=<dir>`; for `derive.lsp`, certify that output
   in `gen/wasm-3.0-idiom/` and run `$ACL2 < …/derive.lsp`;
2. `make gen SPEC=3.0 STYLE=idiom`, then `$CERT -j 4
   gen/wasm-3.0-idiom/wasm3`;
3. `python3 …/forms-diff.py <dir> gen/wasm-3.0-idiom`;
4. `$ACL2 < …/otherwise.lsp`;
5. modes and tests as in T3-guard-t-first;
6. `make spec SPEC=3.0 STYLE=idiom`, then
   `sh …/data/T3-conformance/compare.sh tests/spec/results-3.0 tests/spec/results-3.0-idiom`.
