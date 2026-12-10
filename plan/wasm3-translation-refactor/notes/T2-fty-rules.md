# The sample rules in FTY style

- Feeds plan items: T2, "Rewrite the ten sample rules in FTY style" and
  "Check each against the generated function"; input to the user decision
  that follows
- Date: 2026-12-08
- Repo commit: `d938d1e` plus the commit that adds this note
- Status: final

## Summary

Six of the ten sample rules are rewritten in FTY style
(`translate/idiom/fty-style/sample-fty.lisp`). They are the rules that work
on instructions: 1–4, 8 (`Instr_ok/block`) and 10 (the decoder). They use
the prototype's FTY types with `instr` in the spec's families, the option
chosen in T1. The other four (5–7, 9) work on the configuration, the context
and `val`, which are not FTY types in the prototype (user decision
2026-12-08: do the six now).

All six agree with the generated functions:
- rule 1 by a theorem;
- rules 2–4 on 30,940 test lists;
- rules 8 and 10 on the sample's cases.

For rule heads, FTY style is longer: 10–15 lines against 6 for the three
flat rules, about even for the rest. It is also much harder to prove equal
to the generated code.

## Side by side

Rule 1, `Step_pure/select-true`:

```lisp
;; case-match (../sample.lisp)
(defun step-pure-select-true (instrs)
  (case-match instrs
    ((val_1 val_2 (:const (:i32) c) (:select t*?))
     (and (val-p val_1) (val-p val_2) (optionp t*?)
          (not (equal c 0))
          (list (list val_1))))))

;; FTY (fty-style/sample-fty.lisp)
(define step-pure-select-true ((instrs instr-list-p))
  (b* (((unless (and (equal (len instrs) 4)
                     (val? (first instrs)) (val? (second instrs))
                     (num-kind? (third instrs) :const)
                     (control-kind? (fourth instrs) :select)))
        nil)
       ((instr-const c) (instr-num-wrap->val (third instrs)))
       ((unless (and (equal c.numtype '(:i32)) (not (equal c.num_ 0)))) nil))
    (list (list (first instrs)))))
```

(The file writes `acl2::b*`, `acl2::unless` and `acl2::list`: see finding 4.)

| Rule | case-match | FTY | Check of the FTY version |
|---|---:|---:|---|
| 1 `Step_pure/select-true` | 6 | 10 | theorem (12 s) |
| 2 `Step_pure/binop-val` | 6 | 15 | 30,940 tests |
| 3 `Step_pure/br_table-lt` | 6 | 11 | 30,940 tests |
| 4 `Step_pure/br-label-zero` | 12 | 12 | 30,940 tests (against its proved twin) |
| 8 `Instr_ok/block` | 10 | 12 | 16 tests |
| 10 `Binstr`, 12 alternatives | 44 | 49 | 26 tests |

Lines are non-blank and non-comment; helpers are not counted
(`data/T2-fty-rules/results.txt`).

## Findings

### 1. Matching a rule head costs more in FTY style

A rule head is a pattern over several instructions:
`val val (CONST I32 c) (SELECT t?)`. `case-match` states it as one pattern.
FTY style needs a kind test per instruction, then a binder per instruction
to reach its fields.

With the spec's families, the kind test has two levels: the family
(`instr-kind` = `:num`), then the kind within it
(`instr-num-kind (instr-num-wrap->val x)` = `:const`). The helpers
`num-kind?` and `control-kind?` hide this. A generator would emit one kind
test that skips the family.

FTY's case macros (`instr-case`) need a variable, not an expression, so
each nested case adds a binding. Once inside a case, accessors read well:
`c.numtype`, `lab.instr-star-2`, `bt.labelidx-star`.

### 2. Where FTY style is no worse

- Rule 4 and the typing rule (8) do most of their work after the head:
  searches, recursive calls, context updates. There the two styles are the
  same length.
- The decoder (10) is longer only by the constructor wrappers:
  `(instr-control-wrap (instr-nop))` instead of `'(:nop)`. That again comes
  from the families: a family's constructor builds a family value, and the
  wrap turns it into an `instr`.

### 3. FTY style gives guards; the generated code has none

`sample-fty.lisp` verifies guards for rules 1, 3 and 4 with `instr-list-p`
inputs. Rule 2 calls `$binop_`, whose guard isn't verified. Rules 8 and 10
are in program mode, as their generated versions are.

The guards needed four general lemmas: in-range `nth` of a list type, and
`nthcdr` of `instr-list`. They also needed one fact a leaf type hides:
`n-p` means a natural number. Leaf types are fixtypes around the generated
recognizers, so FTY knows nothing about them. The real emitter has to state
each leaf type's basic fact (T3).

### 4. The prototype's package gets in the way

`W3F` leaves out `LIST`, because the IL has a type named `list`, and it
doesn't import the `b*` binder names. So the code writes `acl2::list` and
`acl2::unless`. Also, field names come from types, not from the spec:
`instr-star-2` for `instr'*`, `labelidx-star` for `l*`. Both are for T3:
- rename the IL's `list` type and import the standard names;
- take field names from the spec's variables where it has them.

### 5. Proving FTY-style code equal to the list-based code is expensive

Each rule comes down to `CAR`/`CDR` facts about each instruction. On the
FTY side those facts are behind `instr-p`, the kind functions and the
accessors. Measured attempts:

- **Rule 1 against its `case-match` twin.** Without T1's bridge it needs a
  shape lemma per kind and a type fact per field, and was still unfinished
  after 200 s. With the bridge, proved against the generated rule in 12 s.
- **Rule 2** (three instructions): over 10 minutes opening `instr-p` for
  each. With the family lemmas instead, out of a 120 s limit after 447
  goals.
- **Rules 3 and 4:** out of a 120 s limit (in the rewriter, and in linear
  arithmetic).

So rules 2–4 are checked by tests: every list of one to four instructions
from a pool of 13 that hits each rule's cases. That is 30,940 lists with no
disagreement; rule 2 applies to 5 of them, rule 3 to 1, rule 4 to 2.

The `case-match` versions prove equal to the generated rules by expansion,
each in under a second, rule 4 aside ([idiom NOTES](../../../translate/idiom/NOTES.md)).
They use the same data shape as the generated code; FTY style works through
a different view of it.

### 6. The bridge and FTY reasoning conflict

T1's equality theorems rewrite FTY leaf types into the generated
recognizers (`labelidx-p` becomes `w3t::labelidx-p`). With them loaded, a
lemma about `labelidx-p` never fires, because the term is rewritten first.
So `sample-fty.lisp` doesn't include the bridge; only the check book does.

This is the open question of the theorems' direction from T1. While both
definitions exist, the bridge is for checking, not for user proofs.

## For the decision

What the side-by-side shows:

- **`case-match`:** shortest rule heads; proved equal to the generated code
  cheaply, so the build could emit a proof per rule; no guards.
- **FTY accessors:** guards and typed fields, and readable field access
  inside a case. Longer heads, two levels deep with families. Equality with
  the generated code is tested, not proved, beyond flat one-instruction
  heads.
- **A mix by rule kind:** `case-match` for rule heads (the `Step` rules),
  FTY accessors where a rule works on one typed value's fields (typing
  rules on an instruction, functions on records). Rules 4 and 8 read the
  same either way.

## Not done

- Rules 5–7 and 9 in FTY style: they need the configuration, the context
  and `val` as FTY types in one package (T3).
- A family-free kind test, field names from the spec, and the package fixes
  (findings 1 and 4): for the emitter.

## Data

`data/T2-fty-rules/results.txt`: line counts, certification times, test
counts, and the proof attempts that didn't finish.

To reproduce: from `translate/`, certify `idiom/fty-style/sample-fty` and
`idiom/fty-style/sample-fty-check`. They need `idiom/sample` and the
prototype's `idiom/fty/instr-split-spec*`, regenerated as in
[T1-fty-equality](T1-fty-equality.md).
