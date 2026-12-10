# Shapes of computed values and function clauses as patterns

- Feeds plan item: T3, "Remove the sources of length", first point (shape
  checks spelled out: computed values and function clauses), stage L1;
  also covers "grammar alternatives tried in turn" as far as a flat `OR`
- Date: 2026-12-09
- Repo commit: `c2827c1` plus the commit that adds this note
- Status: final

## Summary

The `case-match` pass (`il2acl2/idiom.lisp`, style `:idiom`) now also
rewrites what S3 left alone (T3-case-match finding 4). Today's output is
unchanged.

- **Computed values.** A binding followed by shape tests on its variable
  becomes a `case-match` on it. A position that must equal a variable
  bound earlier is `!v`.
- **Function clauses.** The chain `(let ((%R clause)) (if %R (car %R)
  …))` becomes a `cond`, a `case-match` with one clause per spec clause,
  or `(car (or clause …))`.
- **Chains of rule results and grammar alternatives.** `(let ((%R a)) (if
  %R %R rest))` becomes `(or a …)`, flat.
- **Repeated tests** in one chain are dropped.

Measured:

- Non-blank lines of the idiom output: 102,572 → 58,737 (−43%). The
  binary instructions part: 34,976 → 10,296.
- Certification from scratch: 17 min 32 s, against 27 min 59 s
  (T3-guard-t-first).
- Defun-modes: `:guards` 887 → 893, program mode 132 → 103. Nothing is
  lost: 6 functions gain verified guards and 29 grammar functions (the
  whole binary decoder) move from program to logic mode.
- This needs one lemma at the head of the idiom output
  (`%EQUAL-LEN-CONSTANT`, finding 2). Without it 10 functions lose
  verified guards.
- Of 784 changed logic-mode bodies, 732 are proved equal as terms to the
  body before the change; 52 proofs ran out of their 120 s; 65 changed
  functions are in program mode. The official test suite covers all of
  them (below).
- 3.0 tests on the idiom output: builtins 26/26, subtyping 46/46, typing
  24/24, as before.
- Official test suite on the new output: 63,935 of 63,946 commands, the
  totals of S5's run of the idiom output; 257 of 258 scripts identical
  command by command to today's output, `call_indirect` cut off at the
  script limit as before.
- Gates: `make check` and `make check-3.0` pass with unchanged results;
  today's 3.0 output is unchanged, so the engine check is not needed.
- No hypotheses added.

## Examples

`Instr_ok/local.set` is now the sample's rule 7 (`translate/idiom/sample.lisp`):

```lisp
(CASE-MATCH %A1
  ((:LOCAL.SET X)
   (CASE-MATCH %A2
     ((:%->_%% (T^R) (!X) NIL)
      (AND (< X (ACL2::LEN (CONTEXT->LOCALS C^U)))
           (LET* ((%T572 (NTH X (CONTEXT->LOCALS C^U))))
             (DECLARE (IGNORABLE %T572))
             (CASE-MATCH %T572
               ((& !T^R)
                (LIST (%RULE "Instr_ok/local.set" T))))))))))
```

`$default_` (50 lines before) is the sample's rule 9:

```lisp
(COND ((INN-P %A0) (LIST (LIST :CONST %A0 0)))
      ((FNN-P %A0) (LIST (LIST :CONST %A0 ($FZERO ($SIZE %A0)))))
      ((VNN-P %A0) (LIST (LIST :VCONST %A0 0)))
      (T (CASE-MATCH %A0
           ((:REF ((:NULL) . &) &) (LIST (LIST :REF.NULL_ADDR)))
           ((:REF NIL &) NIL))))
```

`$size` is `(CASE-MATCH %A0 ((:I32) 32) ((:I64) 64) ((:F32) 32) ((:F64) 64))`.

`Step_read/memory.fill-succ` checks its given result with `!`:

```lisp
(CASE-MATCH %A0
  ((:|%;%| & ((:CONST AT I) VAL (:CONST AT N) (:MEMORY.FILL X)))
   (CASE-MATCH %A1
     (((:CONST !AT !I) !VAL (:STORE (:I32) (8 . &) !X &)
       (:CONST !AT %T625) !VAL (:CONST !AT %T629) (:MEMORY.FILL !X))
      …
```

Clauses that keep tests after their pattern stay wrapped (`$tagsxt`):

```lisp
(CASE-MATCH %A0
  (NIL NIL)
  (& (CAR (OR (CASE-MATCH %A0
                (((:TAG JT) . XT-STAR)
                 (AND (TRUE-LISTP XT-STAR)
                      (LIST (APPEND (LIST JT) ($TAGSXT XT-STAR))))))
              (CASE-MATCH %A0
                ((& . XT-STAR)
                 (AND (TRUE-LISTP XT-STAR) (LIST ($TAGSXT XT-STAR)))))))))
```

## What the pass does now

The pass walks every term of a body (`xform`), not only its top chain.

| Today's form | Becomes | Why it is the same |
|---|---|---|
| `(v := e)`, then shape tests on v (in any chain) | `(let* ((v e)) (case-match v (pattern rest)))` | S3's walk with v as the only root |
| `(equal position w)`, w bound before the match | `!w` in the pattern | `case-match` tests `!w` with `equal` |
| `(equal position w)`, position named by a temporary | the temporary is replaced by w | they are equal after the test |
| a test the chain has already made | dropped | tests are pure; a test that mentions a variable bound in between is kept |
| `(let ((%R a)) (if %R %R rest))` | `(or a rest…)`, flat | `or` is `(if a a rest)`; ACL2 evaluates `a` once (checked in logic mode without guards, in program mode and with guards) |
| clause chain `(let ((%R c)) (if %R (car %R) rest))` | see below | |
| top-level `(or alt …)` | each alternative matched against the formals | |

A function clause is a chain that ends in `(list result)`. After its
heads are matched against the formals:

- tests, then only bindings: a `cond` clause `((and tests) result)`;
- a pattern of one formal, then only bindings: a `case-match` clause
  `(pattern result)`. Consecutive ones on the same formal share one
  `case-match`. Clauses that follow go under a last clause `&`;
- anything else (tests after a pattern, patterns of two formals) stays
  wrapped, with its heads as patterns. A run of these is `(car (or c1 …
  cn))` when nothing follows, since `(car nil)` is `nil`, and today's
  `(let ((%R (or …))) (if %R (car %R) rest))` otherwise.

A clause's name for a whole formal (`Inn` for `%A0`) is replaced by the
formal. The formal takes the name when all clauses that name it agree
(`$minat (AT_1 AT_2)`); else it stays `%A0`.

## Measured

### Lines (`data/T3-shapes/lines.txt`)

Non-blank lines, before (the output of `c2827c1`) and after:

| Part | Before | After |
|---|---:|---:|
| 1_1–1_4 syntax | 16,997 | 11,521 |
| 2_0–2_4 validation | 15,102 | 11,227 |
| 3_x numerics | 8,441 | 5,036 |
| 4_0–4_4 execution | 19,614 | 14,075 |
| 5_x binary | 41,904 | 16,524 |
| all (with 0_x) | 102,572 | 58,737 |

Occurrences: `(TRUE-LISTP` 2,401 → 1,162; `(EQUAL (ACL2::LEN` 1,265 →
192; `(CONSP` 2,007 → 981; `(CAR ` 6,348 → 4,272; `(CDR ` 6,381 → 3,310;
`CASE-MATCH` 924 → 2,307 (790 on a temporary); `LET ((%R` 961 → 161;
`(COND` 2 → 67.

The binary parts shrink because the 498 alternatives of `GRAM/BINSTR` no
longer nest: ACL2's printer broke nearly every line of the nested chain.
The alternatives are still tried in turn (the plan's "dispatch on the
opcode byte" is not done).

### Defun-modes (`modes-shapes.lsp`, `modes-vs-t-first.txt`)

Against T3-guard-t-first: `:guards` 887 → 893, `:logic` 1,060 → 1,083,
`:program` 132 → 103; 35 functions change, none for the worse.

- Program → logic (29): `GRAM/BINSTR`, `GRAM/BEXPR`, `GRAM/BFUNC`,
  `GRAM/BCODE`, `GRAM/BELEM`, `GRAM/BDATA`, `GRAM/BGLOBAL`, `GRAM/BTABLE`,
  their sections and repetition helpers. Their termination proof now goes
  through.
- Logic → guards (6): `$SETPRODUCT_`, `$SETPRODUCT1_`, `CVTOP__-P`,
  `VEXTBINOP__-P` (the guard S3 lost, T3-case-match finding 3),
  `INSTR_OK/R-VEXTRACT_LANE`, `INSTR_OK/R-VREPLACE_LANE`.

Without the lemma (`modes-no-len-lemma.lsp`): `:guards` 881; 10 lose
verified guards (`UNOP_-P`, `LOADOP_-P`, `STOREOP_-P`, `VBINOP_-P`,
`VEXTUNOP__-P`, `VEXTTERNOP__-P`, `$MINAT`, `INSTR_OK/R-MEMORY.COPY`,
`STEP/R-MEMORY.GROW-FAIL`, `STEP/R-TABLE.GROW-FAIL`) and 4 gain them.

### Certification (`times.txt`)

From scratch, `-j 4`: 17 min 32 s (18 min 34 s without the lemma),
against 27 min 59 s. `4_3` 517 s (582 s without the lemma, 1,047 s
before); `5_3` 43 s.

### Body equality (`body-equal.lsp`, `body-equal-results.txt`)

The new output is loaded. For each function whose body differs from the
body in the output of `c2827c1`, `(thm (equal new old))` runs with every
`W3S` function disabled, `LEN` only through `equal-len-constant`, no
induction, 120 s. Unlike S3's script it compares two idiom outputs (the
old one read as text), since the idiom output no longer equals today's
as terms (FTY accessors).

| | Functions |
|---|---:|
| body unchanged | 1,230 |
| changed, logic mode: tried | 784 |
| proved equal | 732 |
| not proved in 120 s | 52 |
| changed, program mode (not provable) | 65 |

Not proved: 50 numerics functions with many clauses (`$BINOP_`,
`$UNOP_`, `$RELOP_`, `$CVTOP__`, the `$IV…`/`$FV…` vector operations),
`GRAM/BINSTR` (498 alternatives) and `STEP_READ/R-MEMORY.FILL-SUCC`. None failed with a counterexample: each
ran out of time in case splitting. A second run with a 20 s limit also
lost `STEP_READ/R-MEMORY.COPY-GT` and `-LE`, so these proofs are slow,
not wrong. The numerics functions are also covered by the official
suite's numeric scripts.

The first run took about two hours, nearly all of it in the 52 timeouts.
`(assign skip '("NAME" …))` leaves functions out of a rerun.

### Tests and gates

- 3.0 test books on the idiom output (`data/T3-fty-accessors/sem-tests/run.sh`):
  builtins 26/26, subtyping 46/46, instruction typing 24/24.
- Official test suite (`make spec SPEC=3.0 STYLE=idiom`, 8 sessions,
  60 min 41 s): 63,935 of 63,946 commands pass; 257 scripts done, 1
  timeout, 0 crashed; `assert_return` + `assert_trap` outside `gc/`
  57,042 of 57,048. These are the totals of S5's idiom run
  (T3-conformance), and `FAILKINDS` is identical to S5's. Against
  today's results of S5 (`compare.sh`): 257 scripts identical command
  by command; `call_indirect` differs only in where the 3,600 s limit
  cut it (87 commands, 89 in today's run).
- `make check` passes. `make check-3.0` passes: 26/26, 8724/8724,
  1008/1008, 480/480, 46/46, 24/24, stubs 0; today's output regenerates
  unchanged and `modes-3.0.lsp` is unchanged.
- Two runs of `make gen SPEC=3.0 STYLE=idiom` write identical files.

## Findings

1. **The flat `OR` is worth more than the patterns.** 25,400 of the
   43,800 lines saved are in the binary parts, and the decoder becomes a
   logic-mode function. The plan's point "grammar alternatives tried in
   turn" was about length; the length is gone without the dispatch. A
   `case` on the first byte would still save the repeated `(CONSP %S)
   (EQUAL (CAR %S) n)` and make decoding faster.
2. **`case-match` callees need a `len` lemma.** `case-match` tests a list
   of n elements as n `CONSP`s and a final `NIL`; recognizers and the
   remaining shape tests say `TRUE-LISTP` and `(LEN x) = n`. A caller's
   guard proof must relate the two (`UNOP_-P` failed at `(NOT (CDR %A0))`
   from `(EQUAL (LEN (CDR %A0)) 0)`). `fty-idiom` now writes
   `%EQUAL-LEN-CONSTANT` first in the idiom output (`with-len-lemma` in
   `il2acl2/fty.lisp`): `(len x) = n`, n a constant, as a chain of
   `consp`s. It is a rewrite rule, enabled in the whole output. It adds a
   name to `W3S` only.
3. **Where clauses stay wrapped.** 30 functions have `(car (or …))`.
   Their clauses have a test after the pattern, nearly always
   `TRUE-LISTP` of a rest variable. `case-match` has no guard on a
   clause, so such a clause can't fall through to the next one.
4. **What is left of the shape tests.** The 1,162 `TRUE-LISTP` are type
   tests of list variables (`INSTR-STAR`), which a pattern can't say.
   Options are still spelled `(OR (NULL x) (AND (CONSP x) (NULL (CDR
   x))))`.
5. **Parameterized recognizers are not reached.** `UNOP_-P` and its
   like test `%X` under a test of the parameter (`(AND (INN-P %A0) (OR
   (AND (CONSP %X) …)))`); only top-level alternatives are matched
   against the formals.

## Not done

- Dispatch on the opcode byte, and per-kind dispatch of typing relations
  (later points of the same plan item).
- The other points of the item: two functions per relation, a helper per
  use site, run-time termination checks, small repeats (`%RULE`,
  `DECLARE IGNORABLE` on every `LET*`).

## Data

`data/T3-shapes/`:

- `lines.txt`: non-blank lines per part and occurrence counts, before
  and after.
- `modes-shapes.lsp`: the defun-modes of the new output;
  `modes-vs-t-first.txt` compares them with
  `T3-guard-t-first/modes-t-first.lsp`. `modes-no-len-lemma.lsp` and
  `modes-no-len-lemma-vs-t-first.txt`: the same without the lemma.
- `times.txt`: certification per book.
- `body-equal.lsp`: the body check; `body-equal-results.txt`: its
  counts, the functions not proved and the program-mode ones.
- `TOTAL-idiom.txt`, `SUMMARY-idiom.txt`, `FAILKINDS-idiom.txt`: the
  official test suite on the new output; `compare.txt`: `compare.sh`
  against today's results.

To reproduce, from `translate/` in `nix develop ..`:

1. the old output: with `il2acl2/idiom.lisp` of `c2827c1`, `make gen
   SPEC=3.0 STYLE=idiom GEN=<dir>`;
2. `make gen SPEC=3.0 STYLE=idiom`, then `$CERT -j 4
   gen/wasm-3.0-idiom/wasm3`;
3. `{ echo '(assign old-dir "<dir>/")'; cat …/data/T3-shapes/body-equal.lsp; } | $ACL2`;
4. modes and tests as in T3-guard-t-first;
5. `make spec SPEC=3.0 STYLE=idiom`, then
   `sh …/data/T3-conformance/compare.sh tests/spec/results-3.0 tests/spec/results-3.0-idiom`.
