# Idiomatic translation: a sample of ten rules

Question: can the SpecTec → ACL2 translation emit code a person can read,
while staying faithful to the rules? This directory holds hand-written
idiomatic versions of ten generated WASM 3.0 functions (`sample.lisp`), each
**proved equal** to the generated function or, where the generated function
is in program mode, **tested** against it. The book certifies
(`cert.pl translate/idiom/sample`).

## The size of today's output

`translate/gen/wasm-3.0/*.lisp` is 349K lines, but 233K of them are blank:
ACL2's printer (`fmt1!` in `il2acl2/emit.lisp`) pads lines once nesting goes
past its right margin. Nearly all of those are in one function, the binary
decoder `GRAM/BINSTR`: 252K lines, 35K of them non-blank, because its 498
alternatives nest one inside the next. About 116K lines have content.

## The sample

| # | Rule | What it exercises | Generated lines | Idiomatic lines | Check |
|---|------|-------------------|----:|----:|---|
| 1 | `Step_pure/select-true` | flat pattern, side condition | 44 | 6 | theorem |
| 2 | `Step_pure/binop-val` | `nt` repeated in the pattern; `c <- $binop_(…)` | 43 | 6 | theorem |
| 3 | `Step_pure/br_table-lt` | list indexing `l*[i]` | 37 | 6 | theorem |
| 4 | `Step_pure/br-label-zero` | sequence split `val'* val^n (BR l) instr*` | 132 (5 functions) | 12 + 4 | theorem (27 lemmas) |
| 5 | `Step_read/local.get` | reading the state | 25 (+32 check variant) | 6 | theorem |
| 6 | `Step/local.set` | updating the state | 25 | 5 | theorem |
| 7 | `Instr_ok/local.set` | typing rule, `x` shared by instruction and type | 43 | 10 | theorem |
| 8 | `Instr_ok/block` | relation premises, extended context | 108 | 10 | 16 tests (program mode) |
| 9 | `$default_` | function clauses, subtype patterns (`Inn`, `Fnn`) | 50 | 7 | theorem |
| 10 | `Binstr` (12 of 498 alternatives) | grammar, nested `in*`, two alternatives on 0x04 | — | 54 | 26 tests (program mode) |

Line counts are non-blank lines, helpers included, comments excluded.

Example, rule 1. Spec:

```
rule Step_pure/select-true:
  val_1 val_2 (CONST I32 c) (SELECT (t*)?)  ~>  val_1
  -- if c =/= 0
```

Idiomatic:

```lisp
(defun step-pure-select-true (instrs)
  (case-match instrs
    ((val_1 val_2 (:const (:i32) c) (:select t*?))
     (and (val-p val_1) (val-p val_2) (optionp t*?)
          (not (equal c 0))
          (list (list val_1))))))
```

The generated version is 44 lines of `CAR`/`CDR`, `TRUE-LISTP` and `LEN`
checks, gensym temporaries and `(DECLARE (IGNORABLE …))` at every level.

## The style

Plain ACL2 built-ins, no new macros:

- **`case-match` for rule heads.** Its pattern language fits SpecTec almost
  exactly: keywords match themselves, the pattern fixes the list shape
  (length included), a variable that occurs twice must match equal values
  (rule 2's `nt`), and `!x` matches a variable bound earlier (rule 7, where
  `x` is in the instruction and in the type). `case-match` takes a variable,
  so a computed subject is bound with `b*` first.
- **`b*` for premises**, `cond` for function clauses, `case` on the opcode
  byte for the decoder.
- **The same data and conventions as the generated code** (keyword-tagged
  lists; a rule returns `(list result)` or `nil`). Each version is a
  drop-in replacement, and the theorems are plain `equal`s.
- A package (`W3I`) where `len` is ACL2's `len`; in `W3T` it is not, which
  is why the generated code writes `ACL2::LEN` throughout.

## What makes the generated code long, and what replaces it

1. **Shape checks spelled out.** Every constructor costs `CONSP`, `EQ` on
   the tag, `TRUE-LISTP` and `LEN` of the arguments, and a `LET*` per
   level. A `case-match` pattern says the same thing.
2. **Two functions per relation**, a check (output given) and `/SPLIT`
   (output computed): rule 5 has both. Emit the computing one; the check
   is `(equal out (car (split in)))` where that is the relation's meaning.
3. **A helper per use site.** `STEP_PURE/MATCH41`, `MATCH45`,
   `STEP_READ/SPLIT/MATCH3`, … are all "every element is a value";
   `ITER50` and friends are `true-list-fix`. Emit one shared helper.
4. **Sequence splits become searches.** Rule 4 tries every split point
   (`SEARCH51`). Since values are never `BR`, the `BR` is the first
   non-value and the split can be computed (`val-prefix-len`). The
   translator would need a fact like "no `val` is a `BR`", which follows
   from the constructor sets of the syntax definitions the IL already has.
5. **Termination checked at run time.** `Instr_ok/block` computes `%SIZE`
   of the whole context at every recursive call to justify termination.
   The recursion is on a part of the instruction, so a measure does this
   statically.
6. **Grammar alternatives tried in turn.** One `case` on the first byte
   replaces the chain wherever alternatives start with different bytes;
   0x04 (`if` with and without `else`) keeps its two alternatives in order.
7. **Smaller repeats:** `$binop_` is called twice in rule 2; every result
   is wrapped in `(%RULE "name" …)` (a no-op tag for the demo's rule
   tracing); the `%TRY-LOGIC-T` wrapper on every event.

## What the proofs say about cost

- Rules 1–3, 5–7, 9 are **proved by expansion**, given one generic rule
  (`equal-len-constant`: `(len x) = n` as a chain of `consp`s) and, for
  speed, `val-p` disabled. Each proof takes under a second. A translator
  could emit these theorems next to each function with the same hints,
  which would give a check that the readable output says exactly what the
  literal translation says.
- Rule 4 **needed 27 lemmas** (about 160 lines): the search fails at every
  split point but one, and `%TAG-LO` starts it there. That is the price of
  an optimization that changes the algorithm. Done per rule it would not
  scale. Done once, for a search parameterized by the element tests, it
  would: prove the general fact once, then instantiate it (functional
  instantiation) for each rule with this shape (`br-label-succ`,
  `return-label`, the `Step_read` handler rules, …).
- The proof found a subtle point: the generated rule 4 never checks that
  `n` is a natural number. It doesn't need to, because a length comparison
  later on (`(len val^n) = n`) forces it. The idiomatic version states
  `(natp n)` outright.
- `$default_` (rule 9) accepts `(REF (NULL . junk) ht)`: the generated
  code checks that the option `null?` is a cons but not that its tail is
  empty. The idiomatic version keeps this to stay equal; a translator that
  checks options strictly would be a small, deliberate change to the
  semantics.

## Open questions for a generator

- Which representation: the same tagged lists (as here, so everything else
  keeps working and equality is checkable), or FTY types
  (`deftagsum`/`defprod`), which read better but change the data and make
  equivalence a refinement proof rather than `equal`.
- Whether the equality theorems are generated and proved as part of the
  build (cheap for most rules, per the above), and what happens to rules
  whose optimized form needs a general lemma (rule 4's family).
- Mangled names (`:LABEL_%{%}%`, `:%->_%%`) are kept here; renaming
  constructors is a data change and belongs with the representation
  question.


## Not pursued: definductive

`std/util/definductive` (Coglio and Jurgensen, 2026 ACL2 Workshop) can state
a relation's rules almost verbatim, and a spike proved eight generated
`Step_pure` rule functions sound against such a definition in under a second
each. Two things ruled it out:
- **It doesn't scale.** It took 53 s for 8 rules, and 16 rules hadn't
  finished after 13 minutes. The recursive relations are large: `Instr_ok`
  plus `Instrs_ok` is 115 rules, the type relations 59, `Step` 36.
- **It doesn't serve the goal.** The goal is readable executable code; a
  non-executable specification layer is a separate project.
