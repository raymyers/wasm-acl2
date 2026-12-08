# FTY types for instr: a generator prototype and its scaling

- Feeds plan item: T1 (a script that generates `fty::deftypes`/`deftagsum`
  with `:layout :list` from the IL; measure scaling on `instr` at 1/4, 1/2 and
  all of its constructors, and stop and report if growth is worse than linear)
- Date: 2026-12-08
- Repo commit: `3991ae0` plus the commit that adds this note (the prototype,
  `translate/idiom/fty/`, and `phase1-prep` in `translate/il2acl2/emit.lisp`)
- Status: final (stopped at the scaling check: a user decision)

## Summary

A prototype generator (`translate/idiom/fty/gen/`) writes FTY types for the
recursive group `instr` from the IL, reusing the translator's name table and
its compiler for what FTY cannot type. Its output certifies under ACL2 master.
FTY's constructors build exactly the generated data.

The certification time of `instr`'s `deftypes` grows faster than linearly in
the number of cases: 2.7 s for 29 cases, 11.6 s for 58, 26.6 s for 87 and
64.6 s for all 116, about n^2.3 (a first run: 2.8, 11.1, 26.6, 61.9 s).
That is the plan's stop condition, so T1 stops here for a user decision
(end of this note). The equality theorems and the mapping of the other type
forms were not started.

## What the prototype does

`gen/run.lsp` (run from `translate/`, with the 3.0 books certified) reads the
IL and config as phase 1 of `il2acl2` does (`phase1-prep`, now a function of
`emit.lisp`, used by both), and writes into `translate/idiom/fty/`:

- `package.lsp`: package `W3F`, ACL2's exports minus the names the prototype
  defines (here only `LIST`). Generated functions keep their `W3T` names.
- `leaves.lisp`: the 40 types `instr` refers to (`blocktype`, `labelidx`,
  `memarg`, …), each as an FTY fixtype around its generated recognizer, and
  the lists and options of them that fields use (46 FTY events in all).
- `instr-K.lisp`: one `fty::deftypes` with a `deftagsum instr :layout :list`
  of the first K cases, and `deflist instr-list`. K = 29, 58, 87, 116 (all).

How an IL case becomes an FTY product:

| IL field type | FTY field | Count in `instr` |
|---|---|---|
| a type name, `(var labelidx)` | typed: `(labelidx labelidx)` | most fields |
| a list of a type, `labelidx*` | a `deflist`, `labelidx-list` | 12 (9 of them `instr*`) |
| an option, `sx?`; an option of a list, `(valtype*)?` | a fixtype with recognizer `nil` or `(v)` | 4 |
| a type with arguments, `num_(numtype)`, or a list or option of one | untyped, checked by `:require` | 22 |
| (case premises) | `:require` | 3 cases |

The `:require` terms come from the translator's own compiler (`crec` for the
field, `cprems` for the premises), so they check what the generated
recognizer checks. FTY must be able to fix a product whose requirement
fails. For each case with a `:require`, the generator finds one valid value
of the case by running the generated `W3T::INSTR-P` on candidates built from
the IL (up to 5000 per case). Every field's `:reqfix` falls back to that
value's field. FTY's obligation is then a ground evaluation. All 25 such cases
got a witness, for example `(:VSHUFFLE (:X (:I8) 16) (0 … 0))` with 16 lanes.

Example (`instr-116.lisp`):

```lisp
(:CONST ((NUMTYPE NUMTYPE :REQFIX (IF (EC-CALL (W3T::NUM_-P NUM_ NUMTYPE)) NUMTYPE '(:I32)))
         (NUM_ :REQFIX (IF (EC-CALL (W3T::NUM_-P NUM_ NUMTYPE)) NUM_ '0)))
        :REQUIRE (EC-CALL (W3T::NUM_-P NUM_ NUMTYPE)))
```

## Findings

### 1. The data fits (probe)

In a probe (`data/T1-fty-scaling/probe.lisp`: `pinstr` with `:nop`, `:br`, `:const` with a dependent field and
`:block` with a body), `:layout :list` constructors build `(:NOP)`,
`(:BR 3)`, `(:CONST :SMALL 5)`, `(:BLOCK 1 ((:NOP)))`. The recognizer rejects
`(:BR 3 4)`, `(:BR 3 . 4)`, `(:NOP . 1)` and a `:const` whose requirement
fails. Its definition was proved equal to the shape the generated recognizers
check (`consp`, tag, `true-listp`, `len`, fields), by expanding it once.

### 2. FTY needs guard-verified recognizers; some generated ones are not

FTY verifies the guards of everything it defines and has no option to skip
that. `W3T::VALTYPE-P`, among others, is not guard-verified, so a fixtype
on it fails. The prototype wraps each leaf as `W3F::NAME-P` with guard `T` and
body `(ec-call (w3t::name-p x))`, and puts every non-primitive call in a
`:require` through `ec-call`. Arithmetic macros become their functions first
(`*` to `binary-*`, `<=` to `not <`). `ec-call` is logically the identity,
so equality proofs see the generated functions.

### 3. Two FTY details that cost a failed certification each

- A `:require` with a field and no `:reqfix` fails FTY's fix proof. A
  `:reqfix` is needed whenever the requirement can fail.
- FTY makes one rewrite rule per conjunct of a `:require`. The `T` that ends
  the translator's `(and … t)` became the illegal rule `T → T`. The
  prototype drops it.

### 4. Leaves: disable the wrapper

With the wrapper predicates enabled, `leaves.lisp` took 99 s, 74 s of it
in one FTY idempotence lemma (and 18 s in `FRAME-P-OF-FRAME-FIX`), because
ACL2 opened the generated recognizers. Disabled right after their definition,
the book takes 4.2 s: the fix lemmas need only a case split and the
evaluation of the predicate on the witness.

### 5. Scaling (the stop condition)

Certification times (`data/T1-fty-scaling/times.txt`; cert.pl, one book at a
time, the books as committed):

| Cases | `deftypes` event | Its `defthm`s | Their prove time | Slowest: `INSTR-KIND-OF-INSTR-FIX-X` | Book |
|---:|---:|---:|---:|---:|---:|
| 29 | 2.7 s | 344 | 0.9 s | 0.18 s | 5.4 s |
| 58 | 11.6 s | 693 | 6.8 s | 1.39 s | 14.6 s |
| 87 | 26.6 s | 1039 | 16.9 s | 4.27 s | 29.8 s |
| 116 | 64.6 s | 1422 | 38.5 s | 10.32 s | 68.4 s |

A first run of the same books gave `deftypes` times of 2.8, 11.1, 26.6 and
61.9 s; cert.pl took 65.6, 65.9 and 68.8 s for the book of all cases in three
runs.

Doubling the cases multiplies the time by 4.3 (29 to 58) and by 5.6 (58 to
116); from 29 to 116 the time grows 24 times for 4 times the cases, about
n^2.3. The number of theorems grows linearly (about 12 per case); the cost of
each grows with the number of cases, because FTY's lemmas about the
fixing function (`INSTR-FIX`), the kind and the count case-split over every
case. Besides `INSTR-KIND-OF-INSTR-FIX-X`, the four flag lemmas of the
mutual recursion take about 1.7 s each at 116 cases and `VERIFY-GUARDS
INSTR-FIX` 3.1 s. Including `leaves` costs 2.5 s in every row.

`instr` has 116 cases (T1's text said hundreds). It is the largest variant of
the IL: the next largest recursive group
has 41 cases over 8 types (`typeuse` … `rectype`; the IL survey in
`data/T1-fty-scaling/il-type-forms.txt`). The total for all of the syntax was
not measured.

## Not done

- The equality theorem `(equal (w3f::instr-p x) (w3t::instr-p x))`.
- Native FTY types for the leaves (they are wrappers here), and the mapping
  of the remaining IL forms (records, subtypes, parameterized types, mutual
  recursion beyond `instr`).

## Decision for the user

The `instr` types certify in about 65 s, growing about as n^2.3 in the
number of cases. Options:

1. **Accept it**: about 65 s is a one-time cost per change of the 3.0 output
   (`check-3.0` is 323 s now). Go on with T1 as planned.
2. **Split `instr`**: several smaller `deftagsum`s (by family: control,
   numeric, vector, memory, …) joined by a `deftranssum`, which keeps the
   same data. Measure that before going on; not tried.
3. **Use FTY only below a size**: keep the generated recognizer for `instr`
   and use FTY types for the smaller types.

## Data

`data/T1-fty-scaling/`:

- `times.txt`: per book, the `deftypes` event, the count and prove time of its
  `defthm`s and the six slowest events (`events.py` extracts them from the
  `.cert.out`).
- `probe.lisp`: the FTY probe of finding 1 (run it with `acl2 < probe.lisp`).
- `survey.py`: counts the IL's type forms (`il-type-forms.txt`) and lists the
  field types and premises of one type (`instr-fields.txt`):
  `python3 survey.py translate/il/wasm-3.0.il.sexp [type]`.

To reproduce: from `translate/`, in `nix develop ..`, certify
`idiom/fty/gen/gen-fty`, run `acl2 < idiom/fty/gen/run.lsp`, then certify
`idiom/fty/leaves` and `idiom/fty/instr-K` one at a time.
