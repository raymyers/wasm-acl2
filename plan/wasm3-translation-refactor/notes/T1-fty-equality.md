# Each FTY recognizer `equal` to its generated one

- Feeds plan item: T1, "Prove each FTY recognizer `equal` to its generated
  one (`instr-p`, `val-p`, …), as a theorem the build emits for each type"
- Date: 2026-12-08
- Repo commit: `edbfca0` plus the commit that adds this note
- Status: final

## Summary

The prototype generator (`translate/idiom/fty/gen`) now writes, next to
each FTY book, a `<book>-equal.lisp` that proves every FTY recognizer of
the book `equal` to the generated `W3T` one. All eight certify under ACL2
master: the `typeuse` group, the records, `ref`, the full `instr` (116
cases) and the four `instr` splits, among them the spec's families (the
option chosen). Times: 3–7 s for the small groups, 55 s for the full
`instr`, 22–26 s for each split (`data/T1-fty-equality/results.txt`).

The theorems are `(equal (w3t::instr-p x) (instr-p x))` in recursive
groups and `(equal (fieldtype-p x) (w3t::fieldtype-p x))` elsewhere: the
direction is the one each proof needed, not yet a choice for users (see
"Not done").

## How each kind of type is proved

Six patterns, one per IL type form; the IL has no other forms
([T1-fty-forms](T1-fty-forms.md)). The macros are in
`translate/idiom/fty/support/equal-support.lisp`; the generator emits calls.

| What | Proof |
|---|---|
| leaf wrapper (fixtype around a generated recognizer) | by its definition |
| list (`deflist`) | the translator checks a list with one helper per use (`SUBTYPE-P/ITER0`; nine for `instr*`, `INSTR-P/ITER2` … `ITER16`). `w3t-lists-equal` finds every `W3T` function whose body is "a true list of P" and proves each equal to the FTY list by induction. |
| helper the generator compiles for a `:require` | `aux-equal-w3t` finds the `W3T` helper with the same body (up to names and packages) and proves them equal. |
| non-recursive sum, product, record | both recognizers enabled. |
| self-recursive type (`ref`) | the same, inducting on the FTY recognizer. |
| recursive group (`instr`, `instr-list`) | `w3t-clique-equal`: one flag theorem, inducting on FTY's clique, each recognizer opened once by `:expand`; a list theorem is the conjunction over the `W3T` helpers of that list. |
| split group (the families) | as above, plus three lemmas per family: `INSTR-FAMILY` = k means one of the family's tags; on those tags the generated `instr-p` is the family's recognizer; together, the form the flag proof rewrites with. The last family is `defflexsum`'s default case and gets a lemma with that branch's hypotheses. The flag proof keeps families and `INSTR-FAMILY` closed and opens the generated `instr-p` only once a goal is stable. |

## Findings

### 1. Induct on FTY's clique

The generated clique is 10 functions (`instr-p` and nine list helpers), and
`instr-p` is one disjunction: induction on it has 472 cases, and did not
finish in 10 minutes. FTY's clique is 2 functions with one case per kind:
the flag proof takes 50 s for the full `instr`, 21 s for the spec's
families.

### 2. Open large recognizers once, by `:expand`

Every slow attempt opened a large recognizer by enabling it, or opened
`INSTR-FAMILY`. Measured (all on `instr-split-spec`; data file):

- families and `INSTR-FAMILY` enabled in the flag proof: no progress in 40
  minutes;
- a family lemma with `(equal (instr-family (car x)) k)`: the VEC family
  took over 10 minutes with `INSTR-FAMILY` enabled; with it disabled,
  CONTROL alone took 550 s;
- with `(member-equal (car x) 'tags)`: VEC over 10 minutes; an explicit
  `(or (equal (car x) :t1) …)` splits the goal on each tag first;
- one VEC case (`VUNOP`) with the family recognizer enabled: out of a 30 s
  limit; opened once with `:expand`: 0.42 s.

### 3. FTY's last flexsum kind is a default

`defflexsum`'s recognizer ignores the last kind's `:cond`: its branch is
"none of the others". So the last family (ADMIN) has no `INSTR-FAMILY = 8`
hypothesis, and its lemma has to be stated with the negated others.

### 4. The generated side's duplicates

Nine identical helpers check `instr*` (`INSTR-P/ITER2` … `ITER16`), one per
place the IL writes `instr*`; the same holds for other lists. The equality
theorems need one lemma each. Anyone proving about the generated functions
meets them too.

## For people proving about these types

Findings 1–3 are about the bridge between the two definitions: once the
build emits FTY as the only definitions (T3), the `W3T` recognizers and
these theorems go, and their proof patterns with them. Finding 2 is not: a
user who enables `instr-p` (116 cases), a family recognizer, or
`INSTR-FAMILY` meets the same slowdowns. What keeps them away:

- keep recognizers disabled (FTY's default) and open one with `:expand`;
- leave `INSTR-FAMILY` closed; reason about one family at a time;
- use the lemmas FTY emits with each type (`instr-kind`, `instr-case`,
  accessors, fix and count theorems), which is T2's rule style.

The family split helps here: each family is a small sum on its own.

## Not done

- The direction of the theorems for users: rewriting `W3T` to FTY
  everywhere is the useful one while both exist; the non-recursive groups
  rewrite the other way today.
- One list type per element type in the generated code (finding 4): T3.
- The theorems are emitted by the prototype generator into
  `translate/idiom/`, not by the build; the build emits them when it emits
  FTY (T3).

## Data

`data/T1-fty-equality/results.txt`: each book's DEFTHM count and time, and
the dead ends with their measurements.

To reproduce: from `translate/`, certify `idiom/fty/support/equal-support`
and `idiom/fty/gen/gen-fty`, run `acl2 < idiom/fty/gen/run.lsp` (and
`run-typeuse.lsp`, `run-records.lsp`, `run-ref.lsp`), then certify each
`*-equal` book.
