# One helper per body, and bindings that say nothing

- Feeds plan item: T3, "Remove the sources of length", L3 (a helper per use
  site) and L7 (small repeats)
- Date: 2026-12-09
- Repo commit: `cb1911e` plus the commit that adds this note
- Status: final

## Summary

Two passes over the finished idiom output (`translate/il2acl2/idiom.lisp`,
called from `fty-idiom-2`). Today's output is unchanged.

- **Non-blank lines of the parts: 55,716 → 45,543** (`data/T3-tidy/lines.txt`),
  and 42,963 after the second pass (finding 4).
  Binary instructions 10,296 → 7,393, execution instructions 6,370 →
  4,898.
- **L3, shared helpers:** 178 of the 434 generated helpers (`/ITER`,
  `/MATCH`, `/ALL`, …) had the definition of an earlier helper and are no
  longer emitted; their callers call the earlier one. The header of
  `wasm3.lisp` lists the pairs. 1,939 → 1,761 functions.
- **L7, bindings:** `(DECLARE (IGNORABLE …))` 5,742 → 146 lines; bindings
  of temporaries 5,376 → 3,133.
- **Every function is the same.** All 1,939 old functions were compared
  with the function that stands for them now: 943 are textually identical,
  996 are equal as terms after macro expansion and beta-reduction, 0 fail
  (`data/T3-tidy/same-bodies.lsp`, no prover involved).
- Defun-modes: none of the 1,761 remaining functions changes
  (`modes-vs-derived.txt`). Certification 10 min 18 s.
- 3.0 tests on the idiom output: 26/26, 46/46, 24/24. `make check` and
  `make check-3.0` pass.
- No hypotheses added.

Before and after, a grammar alternative:

```lisp
(LET* ((%T900 (CADR %T898))
       (%T901 %T900)
       (%T902 (GRAM/BTYPEIDX %T901)))
  (DECLARE (IGNORABLE %T900 %T901 %T902))
  (AND %T902
       (<= (ACL2::LEN (CADR %T902)) (ACL2::LEN %T901))
       (LET* ((%T903 (CAR %T902))
              (X %T903)
              (%T904 (CADR %T902))
              (%T905 %T904)
              (%T906 %T905))
         (DECLARE (IGNORABLE %T903 X %T904 %T905 %T906))
         (LIST (%RULE "Binstr/#94" (LIST :ARRAY.FILL X)) %T906))))
```

```lisp
(LET* ((%T900 (CADR %T898))
       (%T902 (GRAM/BTYPEIDX %T900)))
  (AND %T902
       (<= (ACL2::LEN (CADR %T902)) (ACL2::LEN %T900))
       (LET* ((X (CAR %T902)) (%T904 (CADR %T902)))
         (LIST (%RULE "Binstr/#94" (LIST :ARRAY.FILL X)) %T904))))
```

## Findings

### 1. What the binding pass does (`tidy-parts`)

For `LET` and `LET*`:

- a binding whose variable is not used goes;
- a temporary bound to a variable is replaced by that variable;
- a temporary whose value gets the IL's name further in (`(X %T903)`)
  takes that name where it is bound;
- the `IGNORABLE` declarations go, since every variable left is used; of a
  function's formals only the unused ones stay declared;
- a last conjunct that is itself an `AND` is spliced into its `AND`.

A substitution that a binder in between would capture is not made. A
function with a form the pass does not know (`MV-LET`, `LAMBDA`) is left
alone. The 146 `IGNORABLE` lines left are those of unused formals and of
such functions.

An `AND` nested as a first conjunct is not spliced: `(and (and a b) c)` and
`(and a b c)` are different terms, though equal. One function
(`VCVTOP__-P`) showed this in the check, and the pass was narrowed so
that the check stays purely syntactic.

### 2. What the sharing pass does (`share-helpers`)

A helper that is not in a mutual recursion, and whose `defun` is that of
an earlier helper but for its own name and the numbers of its temporaries,
is dropped; later events are renamed, inside hints too. The parts are in
include order, so the earlier helper is defined wherever the later one
was. Guards are part of the comparison: two helpers with different guards
stay two.

The largest groups (`data/T3-tidy/shared-helpers.txt`): `GRAM/BNAME/ITER12`
stands for 31 others, `STEP_PURE/MATCH30` ("every element is a value") and
`$LIFT_RESULT/ITER1` for 26 each, `$FVUNOP_.FABS_/ITER4` for 18.

**The shared helper keeps the name of its first use.** `Step` now calls
`STEP_PURE/MATCH30`. A name from what the helper does (`val-list`…) would
read better; the pass has no source for one. Not done.

256 helpers remain.

### 3. The check

`same-bodies.lsp` reads the old and the new output, renames the old
functions by the header's pairs, translates both bodies in the world of
the new output and beta-reduces every `LAMBDA` with ACL2's
`remove-lambdas`. Unused bindings, aliases and renamings all vanish under
beta-reduction, so the terms must be `EQUAL` as objects, and are. A
dropped helper is compared with the one that replaces it.

This is stronger than the prover-based `data/T3-shapes/body-equal.lsp`
(which left 52 functions unproved for time) and takes under a minute.

### 4. Second pass: inversion lemmas, parts used once

Two more changes after the first commit (`5af3914`), in the same way.
Non-blank lines 45,543 → 42,963 (`data/T3-tidy/lines-2.txt`; syntax of
instructions 6,711 → 5,202).

- **Inversion lemmas as plain `DEFTHM`.** Each of the 400 lemmas (guard
  support, 305 of them in `1_3`) was one alternative of a `(make-event
  '(:or (with-prover-step-limit 200000 (defthm …)) (value-triple
  '(:not-proved …))))`, five more lines each. All 400 are proved
  (checked in the world of the certified output), so the fallback never
  ran. **A lemma that fails after a change of the spec now stops the
  certification of its book** where it was skipped before.
- **A temporary that holds a part of a variable** (`(car x)`, `(cadr
  x)`, `(nth 2 x)`) **and is used once** is written where it is used,
  unless it is the subject of a `case-match`.

Checks: modes of the 1,761 functions unchanged; `same-bodies.lsp` against
the output of `5af3914`: 1,678 textually identical, 83 equal after
beta-reduction, 0 failures (`same-bodies-2.txt`); 3.0 tests 26/26, 46/46,
24/24; both gates pass.

The check needed one more normalization. ACL2's `translate` writes `(list
(list :mut))` as a constant when it is under a `LAMBDA` and as nested
`CONS` calls otherwise, so nine grammar functions compared unequal though
they were. The script now writes a `CONS` of two constants as the
constant on both sides.

### 5. Official suite on the final output

`make spec SPEC=3.0 STYLE=idiom` on the output after the second pass:
64,013 of 64,018 commands pass, 258 scripts done, none timed out or
crashed; the 5 others are exhaustion assertions the driver skips. The
per-script summary is the same file as after L4
(`data/T3-static-measure/SUMMARY-idiom.txt`), and against today's output
255 scripts are identical command by command, the other three differ only
where today's times out (`data/T3-tidy/compare.txt`). The machine slept
during the run, so its wall time says nothing.

### 6. Found by reading the output, not done

- One `(%TRY-GUARDS-T 20 NAME)` line follows every event: about 1,500
  lines. Folding it into the wrapper before it changes a macro of
  `translate/rt/`, which today's output and the engine also load.
- FTY accessors are written as chains `(CDR (CAR (CDR (CDR …))))`.
- `GRAM/BINSTR` is one function of about 6,400 lines (L5).

## Evidence

- `data/T3-tidy/same-bodies.lsp`, `same-bodies.txt` and
  `same-bodies-2.txt` (its results).
- `SUMMARY-idiom.txt`, `TOTAL-idiom.txt`, `compare.txt` (official suite).
- `lines.txt`, `lines-2.txt`, `shared-helpers.txt`, `modes-tidy.lsp`,
  `modes-vs-derived.txt`.
