# One helper per body, and bindings that say nothing

- Feeds plan item: T3, "Remove the sources of length", L3 (a helper per use
  site) and L7 (small repeats)
- Date: 2026-12-09
- Repo commit: `cb1911e` plus the commit that adds this note
- Status: final; the official suite was run once at the end of the session
  for all changes after `cb1911e` (see the plan's Current state)

## Summary

Two passes over the finished idiom output (`translate/il2acl2/idiom.lisp`,
called from `fty-idiom-2`). Today's output is unchanged.

- **Non-blank lines of the parts: 55,716 → 45,543** (`data/T3-tidy/lines.txt`).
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

256 helpers remain, 255 distinct before the binding pass and one more
group merged after it.

### 3. The check

`same-bodies.lsp` reads the old and the new output, renames the old
functions by the header's pairs, translates both bodies in the world of
the new output and beta-reduces every `LAMBDA` with ACL2's
`remove-lambdas`. Unused bindings, aliases and renamings all vanish under
beta-reduction, so the terms must be `EQUAL` as objects, and are. A
dropped helper is compared with the one that replaces it.

This is stronger than the prover-based `data/T3-shapes/body-equal.lsp`
(which left 52 functions unproved for time) and takes under a minute.

### 4. Found by reading the output, not done here

- 400 inversion lemmas (guard support, mostly in `1_3`) each sit in a
  5-line `MAKE-EVENT … :OR` fallback: about 2,000 lines of wrapper.
- One `(%TRY-GUARDS-T 20 NAME)` line follows every event: about 1,500
  lines.
- FTY accessors are written as chains `(CDR (CAR (CDR (CDR …))))`.

## Evidence

- `data/T3-tidy/same-bodies.lsp`, `same-bodies.txt` (its result).
- `lines.txt`, `shared-helpers.txt`, `modes-tidy.lsp`,
  `modes-vs-derived.txt`.
