# FTY types for instr: a generator prototype and its scaling

- Feeds plan item: T1 (a script that generates `fty::deftypes`/`deftagsum`
  with `:layout :list` from the IL; measure scaling on `instr` at 1/4, 1/2 and
  all of its constructors, and stop and report if growth is worse than linear)
- Date: 2026-12-08
- Repo commit: `3991ae0` plus the commit that adds this note (the prototype,
  `translate/idiom/fty/`, and `phase1-prep` in `translate/il2acl2/emit.lisp`)
- Status: final (stopped at the scaling check: a user decision; option 2
  measured at the user's request, §6)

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

Option 2, measured afterwards (§6): `instr` split into the spec's 8 families
of instructions certifies in 38 s and includes in 0.46 s (one sum: 68 s and
1.6 s), with the same data and the same constructor and accessor names.
Recommended for users.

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
- `instr-split-G.lisp`: all cases, split into families (§6). G = 8, 16, 32,
  or `spec`.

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

### 6. Option 2 measured: `instr` in families

The user asked which option is best for the users of the types, not only for
certification, and to measure option 2.

**Design.** FTY's `deftranssum`, which the option named, refuses recursive
members ("mutually recursive transsum members aren't supported",
`data/T1-fty-scaling/probe-transsum.lisp`), so the join is a `defflexsum`:

- The 7 recursive cases (`BLOCK`, `LOOP`, `IFELSE`, `TRY_TABLE`, `LABEL_`,
  `FRAME_`, `HANDLER_`) stay direct products of `instr`.
- The other 109 go into families. Each family is a `deftagsum` defined before
  the group, and joins `instr` as a product whose value is the family's own
  value, so the data is unchanged.
- A disabled function `INSTR-FAMILY` maps a tag to its family number, and
  each family's `:cond` tests it. My first version used a disjunction of the
  family's tags, and ACL2 case-split on them all: `INSTR-KIND-OF-INSTR-FIX-X`
  alone took 120 s, the book 164 s.
- The other things FTY's proofs needed: fields accessed with `car`/`cdr`
  chains, not `nth`, for the fix function's termination; and three lemmas per
  family (its `INSTR-FAMILY`, the same of its fix, and that its values carry
  no other tag).
- A recursive family nested in the group fails: the wrapper calls the
  family's recognizer on the same value, and the lemmas FTY needs cannot be
  placed before its proofs. Hence the direct products.
- Families keep the one-sum names: `instr-const`, `instr-const->numtype`.
- Generator: `fty-split` in `gen-fty.lisp`. `run.lsp` gives the family
  sizes 8, 16 and 32 and the spec's families.
- The spec's families: the IL does not keep the spec's groups of `instr`
  (`syntax instr/num`, `instr/vec`, … in `1.3-syntax.instructions.spectec`).
  The 8 families are `CONTROL` 20, `VARIABLE` 5, `TABLE` 8, `MEMORY` 12,
  `REF` 27, `NUM` 6, `VEC` 22 and `ADMIN` 9 (`TRAP` and the reference
  values). Measured with a hand list of tags; after the decision they come
  from a procedure (§7), which gives the same file byte for byte.

**Certification** (`data/T1-fty-scaling/times-split.txt`; cert.pl, one book
at a time; all 116 cases):

| Version | Families | Book | `deftypes` event | Slowest theorem |
|---|---:|---:|---:|---:|
| one sum (§5) | 1 | 65.6–68.8 s | 61.9–64.6 s | 10.3 s |
| spec's families | 8 | 38.3 s | 13.3 s | 2.0 s |
| at most 8 per family | 14 | 47.6 s | 25.0 s | 4.5 s |
| at most 16 | 7 | 32.9 s | 10.0 s | 1.4 s |
| at most 32 | 4 | 30.8 s | 6.6 s | 0.8 s |

The rest of each book is the families' own `deftagsum`s, 1–4 s each. Too many
families is slower again: the join's kind theorems grow with the number of
products.

**For users** (`data/T1-fty-scaling/samples-and-include.txt`):

- Same data. Each version's `INSTR-P` agrees with the generated
  `W3T::INSTR-P` on all 2749 sample values built from the IL (1543 accepted,
  1206 rejected), for the one sum and all four splits.
- Including the book takes 0.46 s split, against 1.6 s for the one sum. Every
  book that uses the types pays this.
- Constructors and accessors are the same (`instr-const`,
  `instr-block->instr-star`).
- Code that cases on recursive cases and `:otherwise` is unchanged:
  `user/user-instr-*.lisp` (a mutually recursive size function with guards,
  return types and congruences) certifies unchanged against every version,
  in 3.6–4.1 s, nearly all of it including books.
- Looking inside a non-recursive case takes two levels: `(instr-case x :num
  (instr-num-case v :const …))` with `v = (instr-num-wrap->val x)`
  (`user/user-api-spec.lisp`). The one sum needs `(instr-case x :const …)`.
  A theorem about that function proved only once the generator emitted two
  lemmas per family: `INSTR-KIND-WHEN-INSTR-NUM-P` and
  `INSTR-NUM-WRAP->VAL-WHEN-INSTR-NUM-P`.
- FTY's optional `CONSP-WHEN-INSTR-P` fails and is skipped by FTY. It is a
  compound-recognizer rule users of the one sum get.

**Growth.** In the one sum every case adds to the cost of every other case's
theorems (§5). Split, a new case costs its family's `deftagsum` and nothing
in the other families. The join grows with the number of families and
recursive cases, not with the number of cases.

### 7. Families by procedure (after the decision)

- `gen/spec-fragments.sh` lists each syntax declaration's case heads from the
  SpecTec source, as `spec-decls.sh` lists declarations: `("instr" "num"
  "1.3-syntax.instructions" ("CONST" "UNOP" …))`. A lowercase head is an
  included type: `instr/admin` has `| ref`, whose cases (`REF.I31_NUM` …)
  join the family.
- `gen/fragments.sh 3.0` runs it over the files the checked-in IL was made
  from (the `FILES` of the flake's `wasm3-il`, from the pinned `wasm-spec`)
  and writes `gen/fragments-3.0.lsp` (100 declarations).
- A source head is the IL mixop up to its first `%` (`IF` for `IF%%ELSE%`,
  `LABEL_` for `LABEL_%{%}%`), so heads match IL cases exactly.
- The hand part is the merge table in `run.lsp`: family name → fragments,
  8 lines (`("CONTROL" "parametric" "br" "call" "exn")`, …).
- The generator fails if a table names a missing fragment, or a
  non-recursive case is in no family or in two. Tested by dropping `elem`
  and listing `num` twice: `:UNCOVERED (:ELEM.DROP) :IN-TWO (:CONST …)`.
- The output, `instr-split-spec.lisp`, is byte-identical to the hand list's,
  so §6's measurements stand.
- T3 moves the scrape into the flake's IL build, next to `spec-decls.sh`.

## Not done

- The equality theorem `(equal (w3f::instr-p x) (w3t::instr-p x))`.
- Native FTY types for the leaves (they are wrappers here), and the mapping
  of the remaining IL forms (records, subtypes, parameterized types, mutual
  recursion beyond `instr`).

## Decision for the user

The `instr` types as one sum certify in about 65 s, growing about as n^2.3
in the number of cases. Options:

1. **Accept it**: about 65 s per change of the 3.0 output, and 1.6 s for
   every book that includes the types.
2. **Split `instr` into the spec's families** (§6, measured): 38 s to
   certify and 0.46 s to include. The data, constructors and accessors are
   the same. Code that reads inside a non-recursive case dispatches in two
   levels. The family table is written by hand, since the IL lacks the
   spec's groups.
3. **Use FTY only below a size**: users get no FTY types for `instr`, the
   type they use most.

**Decided by the user (2026-12-08): option 2.** Families made by a
procedure would be nice; a hand (agent) table is acceptable. No flattening
case macro.

**Recommendation (before the decision): option 2 with the spec's families.** Users include the
types far more often than anyone certifies them, and include is 3.5 times
faster. Certification is 1.8 times faster and grows per family, not with
the whole instruction set. What users pay is the two-level case for
non-recursive cases, named by the spec's own groups (`:num`, `:vec`,
`:memory`), and the family table, a config entry to keep up with the spec.
A flattening case macro could remove the first cost; it was not tried.

## Data

`data/T1-fty-scaling/`:

- `times.txt`: per book, the `deftypes` event, the count and prove time of its
  `defthm`s and the six slowest events (`events.py` extracts them from the
  `.cert.out`).
- `probe.lisp`: the FTY probe of finding 1 (run it with `acl2 < probe.lisp`);
  `probe-transsum.lisp`: FTY refusing `deftranssum` with recursive members.
- `times-split.txt`: as `times.txt`, for the split versions (§6).
- `samples-and-include.txt`: the comparison with `W3T::INSTR-P`
  (`samples-gen.lsp` makes the values from the IL, `samples-compare.lsp`
  checks one version), include times, and the user books' times.
- `user/`: the user books of §6.
- `survey.py`: counts the IL's type forms (`il-type-forms.txt`) and lists the
  field types and premises of one type (`instr-fields.txt`):
  `python3 survey.py translate/il/wasm-3.0.il.sexp [type]`.

To reproduce: from `translate/`, in `nix develop ..`, certify
`idiom/fty/gen/gen-fty`, run `acl2 < idiom/fty/gen/run.lsp`, then certify
`idiom/fty/leaves`, `idiom/fty/instr-K` and `idiom/fty/instr-split-G` one at
a time.
