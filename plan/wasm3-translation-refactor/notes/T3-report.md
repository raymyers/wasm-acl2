# Line count and readability of the idiom output, per family

- Feeds plan item: T3, "Line count and readability, before and after, per
  relation family"
- Date: 2026-12-09
- Repo commit: `5af3914` plus the commit that adds this note
- Status: final for the output of that commit

## Summary

The idiom output (`translate/gen/wasm-3.0-idiom/`) has 37% of the lines of
today's output (`translate/gen/wasm-3.0/`) and 82% of its functions
(`data/T3-report/lines.txt`; lines with something other than white space).

| family | today, lines | idiom, lines | ratio | today, functions | idiom, functions |
| --- | --- | --- | --- | --- | --- |
| auxiliary (`0_*`) | 466 | 368 | 0.79 | 26 | 27 |
| syntax (`1_*`) | 12,557 | 9,068 | 0.72 | 419 | 387 |
| validation (`2_*`) | 19,744 | 9,880 | 0.50 | 594 | 557 |
| numerics (`3_*`) | 7,922 | 3,889 | 0.49 | 233 | 200 |
| execution (`4_*`) | 33,250 | 8,524 | 0.26 | 675 | 422 |
| binary format (`5_*`) | 41,823 | 11,059 | 0.26 | 195 | 168 |
| total | 115,762 | 42,788 | 0.37 | 2,142 | 1,761 |

- Execution and the binary format shrank most: patterns instead of shape
  tests (L1), one function per relation for `Step_read` (L2), and the
  binding pass (L7).
- The syntax shrank least. It is no longer recognizers but FTY type
  definitions with their lemmas, which are long by nature (finding 2).

## Findings

### 1. A rule reads like its SpecTec rule

Lines of the same function in both outputs:

| function | today | idiom |
| --- | --- | --- |
| `INSTR_OK/R-CONST` | 35 | 11 |
| `STEP_READ/SPLIT/R-LOCAL.GET` | 25 | 8 |
| `STEP_PURE/R-BR-LABEL-SUCC` | 22 | 10 |
| `STEP/R-CTXT-LABEL` | 67 | 23 |
| `INSTR_OK/R-BLOCK` | 108 | 60 |

Today's `Instr_ok/const`, 35 lines of `CONSP`, `LEN` and `LET*`, is now:

```lisp
(DEFUN INSTR_OK/R-CONST (C^U %A1 %A2)
  (DECLARE (IGNORABLE C^U))
  (DECLARE (XARGS :GUARD (AND (CONTEXT-P C^U) (INSTR-P %A1) (INSTRTYPE-P %A2))))
  (CASE-MATCH %A1
    ((:CONST NT &)
     (CASE-MATCH %A2
       ((:%->_%% NIL NIL (!NT))
        (AND (NUMTYPE-P NT)
             (LIST (%RULE "Instr_ok/const" T))))))))
```

and `Step_read/local.get`:

```lisp
(DEFUN STEP_READ/SPLIT/R-LOCAL.GET (%A0)
  (DECLARE (XARGS :GUARD (CONFIG-P %A0)))
  (CASE-MATCH %A0
    ((:|%;%| Z ((:LOCAL.GET X)))
     (LET* ((%T211 ($LOCAL Z X)))
       (CASE-MATCH %T211
         ((VAL . &)
          (LIST (%RULE "Step_read/local.get" (LIST VAL)))))))))
```

### 2. What still reads badly

- **Mangled constructors**: `:%->_%%`, `:|%;%|`, `:LABEL_%{%}%`. Renaming
  them is an open decision of the user's (it changes the data).
- **Formals `%A0`, `%A1`** where the rule's conclusion is a pattern and
  not a variable.
- **Temporaries `%T211`** for a computed value that is matched next
  (`case-match` wants a variable).
- **Helper names**: `STEP_PURE/MATCH30` is "every element is a value";
  `STEP_PURE/SEARCH65` is a search for the split of a sequence. The names
  come from where the helper was first needed, not from what it does.
- **The wrappers**: every function sits in `(%TRY-GUARDED-T 20 … :T-FIRST)`
  and is followed by `(%TRY-GUARDS-T 20 NAME)`, which push the code 16
  columns right and cost about 1,500 lines.
- **The syntax parts**: FTY's `deftagsum` with explicit shapes and
  accessors as chains of `CAR`/`CDR`, and 400 inversion lemmas.
- **The binary instructions**: `GRAM/BINSTR` is one function of about
  6,400 lines, a flat `or` of 498 alternatives, each re-reading its opcode.

### 3. The remaining L items, judged on the output

- **L5 (dispatch on the opcode byte)** would restructure that one
  function into a `case` on the first byte. It would read better and
  decode faster; decoding is not what the suite spends its time on, and
  the lines are already gone. Worth doing only for readability of `5_3`.
- **L6 (dispatch a typing relation on the instruction's tag)**: the
  relation is `(or (INSTR_OK/R-NOP …) (INSTR_OK/R-UNREACHABLE …) …)`, and
  each rule function starts with its own pattern. A `case` would not
  remove lines and changes how the relation is admitted; low value.
- **Sequence splits**: 29 `/SEARCH` helpers remain. Computing the split
  changes the algorithm, and by the decision of 2026-12-08 only the test
  suite checks it. It is the one item left that would speed up `Step`.

## Evidence

- `data/T3-report/lines.txt`: lines and functions per part, both outputs.
- Functions quoted from `translate/gen/wasm-3.0/2_3-validation_instructions.lisp`
  and `translate/gen/wasm-3.0-idiom/{2_3,4_3}-*.lisp` at the output of this
  commit.
