# Rule heads as `case-match` patterns

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S3
  (rule heads as `case-match` patterns over the same data)
- Date: 2026-12-08
- Repo commit: `8edba9a` plus the commit that adds this note
- Status: final

## Summary

With `:style :idiom`, a new pass (`il2acl2/idiom.lisp`) rewrites every
generated function whose body is one chain of tests and bindings: the shape
tests on its formals become `case-match` patterns, and the rest of the body
follows unchanged. Today's output is unchanged. The pass runs on the
compiled events, after every other compiler pass, so nothing downstream
reads a `case-match`.

- 749 of the 2,141 functions now start with a `case-match` (986 in all, one
  per formal with a shape). The instruction parts have 543 of them
  (execution 320, validation 223); the rest are relations on types,
  modules and values. 80 more only had a formal renamed (see below).
- Non-blank lines: 115,751 → 93,749 (−19%). Execution instructions 27,356 →
  12,450 (−54%), validation instructions 13,641 → 8,600 (−37%).
- The output reads like the hand-written sample: rules 1, 2, 3, 5, 6 of
  `translate/idiom/sample.lisp` come out with the sample's pattern, and rule
  7 with its `!x`.
- Each rewritten logic-mode body is proved equal, as a term, to today's body
  with every called function uninterpreted: 809 of 810. The proof for the
  other, `DEFTYPE_OK/R0`, didn't finish (finding 6). 19 program-mode
  functions are counted, not proved (S5's test suite covers them).
- Defun-modes are unchanged; one function loses verified guards
  (`VEXTBINOP__-P`, finding 3).
- The idiom output certifies (8 min 13 s from scratch, `-j 4`), the book
  times about as today's. Gates pass, today's 3.0 output byte-identical.
- The second half of the S3 item, the FTY recognizers as guards, is not done:
  it needs the FTY types before the rules (Current state; S3b in the plan).
- No hypotheses added; no equality theorems in the build (user decision
  2026-12-08).

## Examples

`Step_pure/select-true` (44 lines today):

```lisp
(DEFUN STEP_PURE/R-SELECT-TRUE (%A0)
  (DECLARE (IGNORABLE %A0))
  (CASE-MATCH %A0
    ((VAL_1 VAL_2 (:CONST (:I32) C) (:SELECT T-STAR-OPT))
     (AND (VAL-P VAL_1)
          (VAL-P VAL_2)
          (OR (NULL T-STAR-OPT) (AND (CONSP T-STAR-OPT) (NULL (CDR T-STAR-OPT))))
          (NOT (EQUAL C 0))
          (LIST (%RULE "Step_pure/select-true" (LIST VAL_1)))))))
```

`Step_pure/select-false` tests `c = 0`, so the pattern has `(:CONST (:I32) 0)`.
`Step_pure/binop-val` repeats `NT` three times, as the sample does:
`((:CONST NT C_1) (:CONST NT C_2) (:BINOP NT BINOP))`.

`Instr_ok/local.set`, two formals, `x` in both:

```lisp
(DEFUN INSTR_OK/R-LOCAL.SET (C^U %A1 %A2)
  (DECLARE (IGNORABLE C^U %A1 %A2))
  (CASE-MATCH %A1
    ((:LOCAL.SET X)
     (CASE-MATCH %A2
       ((:%->_%% (T^R) (!X) NIL)
        (AND (< X (ACL2::LEN (%GET-FIELD C^U :LOCALS)))
             (LET* ((%T572 (NTH X (%GET-FIELD C^U :LOCALS))))
               ...
```

The context formal is `C^U`, the spec's `C`: today it is `%A0`, and the body
starts with `(LET* ((C^U %A0)) ...)`.

## What the pass does

It reads a body back into steps, the inverse of `build-steps` (an `AND` is
tests, a `LET*` with its `DECLARE` is bindings), and walks them in order:

| Step | Becomes |
|---|---|
| `(true-listp s)` then `(equal (len s) n)` | a list of n elements |
| `(consp s)` | a cons |
| `(null s)`, `(eq/eql/equal s c)` with c constant | the constant (`nil`, keyword, integer; else quoted) |
| `(equal s v)`, v named in the same pattern | v again (a repeated variable) |
| `(equal s v)`, v named in an earlier formal's pattern | `!v` |
| `(v := s)`, s a position | v at that position |
| `(v := formal)` | the formal is renamed v in the whole function |
| any other test or binding | deferred, in its order, after the match |
| a search point, or a variable bound a second time | ends the walk |

Here s is a position: a formal, or `CAR`/`CDR` of a position already known to
be a cons. A position the pattern spells out (a cons or a constant) whose
variable is still used after the match gets bound there, to its path or to
its constant (`(LET* ((RECTYPE (CAR (CDR %A1)))) ...)` in `Deftype_ok`).
A temporary (`%T4`) naming a position the spec also names (`VAL_1`) is
replaced by the spec's name. A pattern variable used nowhere becomes `&`;
one used only for a repeat gets `(DECLARE (IGNORABLE ...))` (2 clauses).
Formals with a shape get one `case-match` each, nested in formal order.

The function is the same because:
- the pattern's tests are the tests the walk took, as `case-match` writes
  them (each `CAR`/`CDR` after its `CONSP`; a list of n elements as n
  `CONSP`s and a final `NIL`);
- the deferred tests and bindings are pure, so running them after the shape
  tests of later positions gives the same conjunction;
- a pattern variable holds the value its binding held (the same path).

The check below confirms it for every logic-mode function.

## Measured

### Body equality (`data/T3-case-match/body-equal.lsp`)

Both outputs are loaded together. For each W3S function whose stored body
differs from today's W3T twin (W3T symbols read as W3S, and the new formal
names mapped back to today's), `(thm (equal new old))` runs with every W3S
function disabled, `LEN` only through `equal-len-constant`, no induction,
60 s limit.

| | Functions |
|---|---:|
| W3S functions with a W3T twin, body unchanged | 1,312 |
| changed, logic mode: tried | 810 |
| proved equal | 809 |
| not proved (`DEFTYPE_OK/R0`) | 1 |
| changed, program mode (not provable) | 19 |

The 829 changed functions are the 749 with a `case-match` and 80 whose
only change is a formal renamed. The script ran in 3 min 52 s; most proofs
take hundredths of a second (`Step_pure/binop-val` 0.01 s, 7,768 prover
steps). The program-mode ones are `Instr_ok` (block, loop, if, try_table,
and their `OUT2` variants), `Expr_ok`, `Expr_ok_const` and the module
relations (`Module_ok/W`, `Func_ok`, `Global_ok`, `Table_ok`, `Data_ok`,
`Elem_ok`, …): `body-equal-results.txt`.

### Lines (`data/T3-case-match/lines.txt`, `nonblank.txt`)

Non-blank lines (all lines in `lines.txt`; ACL2's printer pads long nests
with blank lines):

| Part | Functions | With `case-match` | Today | Idiom |
|---|---:|---:|---:|---:|
| 1_1–1_4 syntax | 418 | 47 | 12,546 | 12,194 |
| 2_0–2_4 validation | 594 | 333 | 19,744 | 13,430 |
| 3_x numerics | 233 | 0 | 7,922 | 7,918 |
| 4_0–4_4 execution | 675 | 366 | 33,250 | 17,926 |
| 5_x binary | 195 | 3 | 41,823 | 41,815 |
| all (with 0_x) | 2,141 | 749 | 115,751 | 93,749 |

The binary parts are almost untouched: grammars are not rule chains (their
alternatives are tried in turn; T3's "dispatch on the opcode byte" item).

### Certification (`data/T3-case-match/times.txt`)

From scratch with `-j 4`: 8 min 13 s, the FTY book (`syntax`, 131.3 s)
included. Book by book, against today's output certified in the same
session's `check-3.0`: 355.6 s against 338.6 s in all; the largest,
`5_3-binary_instructions`, 140.0 against 144.5 s (unchanged by the pass);
`4_3-execution_instructions` 39.6 against 36.3 s.

### Gates

- `make check` (1.0): passes; the IL is reproducible and the 1.0 output
  regenerates unchanged.
- `make check-3.0`: passes (5 min 23 s) with the same results as before:
  numerics 8724/8724, SIMD 1008/1008, 480 relaxed, builtins 26/26,
  subtyping 46/46, typing 24/24, 0 stubs; the mode manifest unchanged.
- Today's 3.0 output regenerated byte-identical (checksums of every file
  before and after), so the engine check is not needed.

Both gates also passed with two earlier versions of the pass.
Two runs of `make gen SPEC=3.0 STYLE=idiom` write byte-identical files
(checked by hand; the idiom output has no `check-gen`).

## Findings

1. **Most of a rule's length was its head.** Execution instructions halve.
   What remains in a rule body is premises and the result.
2. **Deferring is what makes whole patterns.** The generated chain mixes
   shape tests with type tests (`VAL-P`) and computed bindings
   (`N := (len ...)`). Stopping at the first of these left patterns with
   temporaries (`(:REC %T0)`); deferring them gives `(:_DEF (:REC
   SUBTYPE-STAR) I)`. Tests and bindings only ever move later, past shape
   tests.
3. **One guard lost.** `VEXTBINOP__-P` (a parameterized recognizer, not a
   rule) has verified guards today and not in the idiom output. Its guard
   proves in 0.6 s once `equal-len-constant` is enabled: with the
   `case-match` shape the generated `%TRY-GUARDS-T` attempt (no lemmas,
   20 s) no longer finds the proof. Defun-modes are unchanged everywhere.
4. **What the pass leaves alone** (counted in the idiom output):
   - SpecTec functions with several clauses (the `(LET ((%R clause)) (IF %R
     ...))` chains) and recognizers with alternatives (`OR`): their clauses
     are not one chain. They still bind the spec's names to formals, 616
     times (`(LET* ((INN %A0)) ...)`).
   - Shapes of computed values: `(NTH X (%GET-FIELD C^U :LOCALS))` is
     checked by `TRUE-LISTP`, `LEN` and `CAR`/`CDR` after the match. The
     sample binds it and matches it (`case-match lt ((& !vt) ...)`); the pass
     only matches formals.
   - Temporaries with no spec name stay in patterns: 91 pattern lines carry
     a `%T…`, such as the body of `LABEL_` in `Step_pure/br-label-zero`
     (searched by `STEP_PURE/SEARCH51`, T3's sequence-split item).
5. **Formals take the spec's names.** 449 functions now have a named first
   formal (27 today); `C^U` for the context is the common one.
6. **One body proof doesn't finish.** `DEFTYPE_OK/R0` ran out of the 60 s
   limit in subsumption (`quick-and-dirty-subsumption-replacement-step`).
   Retried by hand with no limit, it was interrupted after 627 s with 550
   prover steps: the time goes into clause handling, not rewriting. Its
   body is a fuel relation's rule with a large constant record in a
   `%COMP` call. It is not checked here; S5's test suite exercises it.

## Not done

- The FTY recognizers as guards (the rest of the S3 item): plan S3b.
- Matching computed values, function clauses as `cond`: later T3 items.
- The pass is not in a gate (the idiom output is not); the body check is a
  script to run by hand.

## Data

`data/T3-case-match/`:

- `body-equal.lsp`: the body check; `body-equal-results.txt`: its summary
  and the failures.
- `lines.txt`: per part, functions, functions with `case-match`, lines today
  and in the idiom output; `nonblank.txt`: non-blank lines.
- `times.txt`: certification times per book, today's and the idiom output.

To reproduce, from `translate/` in `nix develop ..`:

1. `make gen SPEC=3.0`, then `make gen SPEC=3.0 STYLE=idiom`;
2. `$CERT gen/wasm-3.0/wasm3 gen/wasm-3.0-idiom/syntax`;
3. `acl2 < ../plan/wasm3-translation-refactor/notes/data/T3-case-match/body-equal.lsp > body-equal.out`,
   then compare the `CHECK-TRY` and `CHECK-OK` names.
