# The run-time size tests of `Step` decided statically

- Feeds plan item: T3, "Remove the sources of length", L4 (termination
  checked at run time, `%SIZE`, instead of a static measure)
- Date: 2026-12-09
- Repo commit: `4093d1a` plus the commit that adds this note
- Status: final for `Step`; 30 size tests remain in other relations (see
  "What remains")

## Summary

Before a recursive call of a relation, the compiler emits a run-time test
that the designated component got smaller (`rec-size-check`,
`compile.lisp`):

```lisp
(OR (< (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR))) (%SIZE (NTH 2 %A0)))
    (AND (EQUAL (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR))) (%SIZE (NTH 2 %A0)))
         (< (%SIZE (LIST (LIST :|%;%| Z INSTR-STAR))) (%SIZE (LIST %A0)))))
```

`%SIZE` is `acl2-count`: it walks the whole instruction sequence at every
level of nesting, so a step costs the square of the depth. The profile of
the official suite's `fac` script had 95% of its samples there.

In the idiom output the four tests of `Step` (rules `ctxt-instrs`,
`ctxt-label`, `ctxt-handler`, `ctxt-frame`) are gone. Today's output is
unchanged.

- **`Step` is the same function.** ACL2 proves `(equal (step^x c) (step
  c))` for every `c`, where `step^x` is the `Step` of the output before
  this change (`data/T3-static-measure/same.lsp`, 2 s).
- Speed, one script at a time (`data/T3-static-measure/time-scripts.txt`;
  loading the driver alone takes 5.6 s):

  | script | before | after |
  | --- | --- | --- |
  | `fac` | 7.9 s | 5.8 s |
  | `left-to-right` | 7.2 s | 6.3 s |
  | `br_table` | 9.0 s | 8.4 s |
  | `bulk-memory--memory_fill` | 163 s | 92 s |

- Official suite, full run (1 h 0 min 32 s, 8 scripts at a time): 64,013
  of 64,018 commands pass, 258 scripts done, none timed out or crashed,
  no `:TIME`. The 5 others are exhaustion assertions the driver skips.
  It is the first run in which every script finishes. Against today's
  output (63,937 of 63,949; `call_indirect` killed): 255 scripts identical
  command by command; `call`, `call_indirect` and `return_call_indirect`
  differ only where today's has `:TIME` or stops.
- Non-blank lines of the parts: 55,656 → 55,716. `4_3` loses 10 lines,
  `0_1` gains 70 (twelve lemmas about `%SIZE`).
- Defun-modes: no function changes (852 `:guards`, 984 `:logic`, 103
  program). Certification 10 min 35 s (10 min 22 s before).
- 3.0 tests on the idiom output: builtins 26/26, subtyping 46/46, typing
  24/24. `make check` and `make check-3.0` pass.
- One hypothesis-like change, recorded here: the search helper
  `STEP/SEARCH21` has five more conjuncts in its leading test (finding 2).
  It differs from the old helper only on arguments its one caller never
  passes; `Step` itself does not differ.

## Findings

### 1. Pattern case: the test is what the pattern says

In `ctxt-label`, `ctxt-handler` and `ctxt-frame` the new component is a
variable that the `case-match` pattern of the formal binds strictly inside
the old component:

```lisp
(CASE-MATCH %A0
  ((:|%;%| Z ((:LABEL_%{%}% N INSTR_0-STAR INSTR-STAR)))
   … (STEP (LIST :|%;%| Z INSTR-STAR)) …
```

`INSTR-STAR` is a proper part of `(NTH 2 %A0)`, so the first disjunct
holds whenever the pattern matches. The translator drops the test
(`idiom.lisp`, "Size tests decided statically"). ACL2 checks this: the
test is the measure conjecture of the call, so the clique is admitted
without the test only if the test is a theorem at that place.

The proof needs two linear lemmas, `%SIZE-CAR` and `%SIZE-CDR`, added to
the ground-zero theory in which the event wrappers prove termination. The
first function of the event carries the theory as a `:hints` declaration.

### 2. Split case: `ctxt-instrs` needs what its caller knows

`ctxt-instrs` recurses on a slice, `(TAKE (- (+ 1 %T9) %K) (NTHCDR %K
%T6))`, inside the search helper `STEP/SEARCH21`. The slice is smaller
than `(NTH 2 %A0)` only if `%T6` is that element, `%T9` is inside it, and
the slice is not all of it. The helper's formals don't say so: only its
caller `STEP/R-CTXT-INSTRS` has matched `%A0` and tested `(< %T9 (LEN
%T6))`. (`TAKE` pads with `NIL` past the end, so the bound is needed.)

The translator adds to the helper's leading test what the caller has
established:

```lisp
(IF (AND (NATP %K) (NATP %LO) (NATP %HI) (<= %LO %K) (<= %K %HI)
         (INTEGERP %T9) (<= %K %T9) (TRUE-LISTP %T6)
         (< %T9 (ACL2::LEN %T6)) (EQUAL %T6 (NTH 2 %A0)))
```

With them ACL2 admits the clique without the size test (lemmas
`%SIZE-SPLIT-1`, `%SIZE-SPLIT-0`, `%TAKE-0`, `%NTHCDR-0`, disabled outside
the hint, and the executable counterpart of `STEP/MATCH13` for the empty
prefix). The new conjuncts cost one `LEN` and one `TRUE-LISTP` of the
instruction sequence per position tried, where the size test walked the
whole tree twice.

Admission alone does not show that `Step` is unchanged here, since the
helper's definition changed. The proof in `same.lsp` does: by induction on
the old clique, the helpers agree under the five conjuncts, and the five
other functions agree everywhere.

### 3. What the translator recognizes

- Pattern: the size test's new component is a variable bound by the
  `case-match` of the formal, at a path strictly below element `i` of it.
- Split: the new component is let-bound to `(take (- (+ 1 J) K) (nthcdr K
  L))` with `J`, `K`, `L` and the old value formals, and the body is `(if
  (and …) … …)`, so there is a place for the tests. Otherwise the test
  stays.

Nothing is dropped on a guess: a wrong drop fails admission in logic mode
and the function falls to program mode, which the modes diff shows. No
function changed mode.

### 4. Where the time goes now

Profiles (`data/T3-static-measure/profiles.txt`, taken after the pattern
case only, with the `ctxt-instrs` test still there): `fac` goes from 313
samples, 95% of them under `%SIZE`, to 63; in `memory_fill` `%SIZE-ACC`
falls to 2% of the samples. In `memory_fill` 59% of the samples are in
`getrusage`. That is probably SBCL's garbage collector reading the clock
(not verified); the rest is `TAKE`, `APPEND`, `NTHCDR` and the memory
rules. Opcode dispatch (L5) and rule dispatch (L6) do not show.

## What remains

30 size tests remain, none on the path of `Step`: `2_3` 18
(instruction typing), `4_1` 7, `2_4` 4, `2_1` 1. They run at validation
and instantiation. Not measured: how much time they take in the suite.

## Evidence

- Translator: `translate/il2acl2/idiom.lisp` (section "Size tests decided
  statically"), `translate/il2acl2/fty.lisp` (`size-lemmas`),
  `translate/il2acl2/emit.lisp` (`defthmd` goes out unwrapped, as `defthm`
  does).
- `data/T3-static-measure/same.lsp`, `old-clique.lsp`: the proof that
  `Step` is unchanged; `same-summary.txt`: its run on the certified
  output.
- `forms-diff.txt`: against the output before, 12 forms only new (the
  lemmas) and the `Step` event changed; every other form is textually the
  same.
- `time-scripts.txt`, `profiles.txt` (`prof.lsp` is the profiling script),
  `times.txt` (certification per book).
- Modes: `data/T3-fty-guards/modes-idiom.lsp` against
  `data/T3-derived-check/modes-derived.lsp`: 1,939 functions, 0 changed.
- Official suite: `make spec SPEC=3.0 STYLE=idiom`;
  `SUMMARY-idiom.txt`, `TOTAL-idiom.txt` (no failure kinds),
  `compare.txt` (`data/T3-conformance/compare.sh` against
  `results-3.0`, today's output).

## Official suite

| script | today's output | idiom output, after L4 |
| --- | --- | --- |
| `call` | 86 of 90, 2 `:TIME` | 88 of 90, 2 skipped |
| `call_indirect` | killed after 89 commands, 3 `:TIME` | 159 of 161, 2 skipped |
| `return_call_indirect` | 71 of 72, 1 `:TIME` | 72 of 72 |

`call` took the full hour of its script limit (its session exits with
124 after its last command). The whole run took the same hour: the wall
time is set by `call`, not by the size tests. For most scripts the gain
is small, since their instruction nesting is shallow; it is large only
where recursion is deep, which is where a step cost the square of the
depth.
