# FTY accessors for record reads

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S4
  (FTY accessors for rules on one typed value's fields). Done before S3c
  (user decision 2026-12-08: "Go ahead and do S4").
- Date: 2026-12-08
- Repo commit: `975f86d` plus the commit that adds this note
- Status: final

## Summary

In the idiom output, a record field read whose record type is known now
uses the record's FTY accessor in place of the literal translation's
`%GET-FIELD`:

```lisp
(< X (ACL2::LEN (%GET-FIELD C^U :LOCALS)))     ; S3b
(< X (ACL2::LEN (CONTEXT->LOCALS C^U)))        ; S4
(NTH X (FRAME->LOCALS ($FOF Z)))               ; $local, through a def's result type
```

- 753 reads become accessor calls, 67 different accessors. 87 reads stay
  `%GET-FIELD`: the reads inside record updates (`C with .labels = …`) and
  the reads whose record type isn't known.
- **A proved bridge per field.** For each field of each of the 17 records,
  the build proves
  `(implies (context-p x) (equal (context->locals x) (%get-field x :locals)))`.
  That is 67 theorems with `:rule-classes nil`, so they change no other proof.
- **Check, by form.** With each accessor mapped back to its `%GET-FIELD`,
  the output is S3b's, form for form. The only additions are the 17
  bridge `ENCAPSULATE`s.
- **The semantics differ only off-type.** Where the value has its declared
  record type, the accessor and `%GET-FIELD` agree (the bridges). Off-type,
  the accessor reads the default record's field. The value's type comes
  from the spec itself: the variable's binder (`C : context`), the
  function's declared result type, or the record field's declared type.
- **Tests.** The 3.0 tests run against the idiom output give the same
  results as today's output: builtins 26/26, subtyping 46/46, instruction
  typing 24/24 (with V8).
- **Modes.** 26 functions lose verified guards, because an accessor's guard
  is its record's recognizer and these functions have no guard that
  implies it (finding 2). No function changes defun-mode.
- **Gates.** `make check` and `make check-3.0` pass with unchanged results,
  and today's 3.0 output is byte-identical.
- No hypotheses were added to the bridge theorems beyond the record's type,
  which is what they state.

## How

- **Compiler** (`compile.lisp`):
  - With `:style :idiom`, `(dot e "F")` compiles to a mark `(:%REC-ACCESS
    id e :F)` when `exp-record-id` knows `e`'s record type. Otherwise it
    compiles to `%GET-FIELD` as before.
  - The record type comes from three places:
    - a variable's binder in the current rule or clause (`(exp "C" (var
      "context"))`, cx `:var-types`, set in `crule` and `cclause`);
    - a def's result type (cx `:def-results`, from `emit.lisp`
      `def-results`);
    - the declared type of the field an enclosing read gives.

    A type that is an alias of a record counts as the record.
  - Today's output never sees a mark: it is unchanged, which the gates
    check.
- **`fty-idiom`** (`fty.lisp`):
  - It turns each mark into `(R->F e)`, named as FTY names the record's
    fields (`rec-field-name`), when the record has an FTY type. Otherwise
    it turns it back into `%GET-FIELD`.
  - It emits, after each record's `DEFFLEXSUM`, one `ENCAPSULATE` with the
    bridge theorems. Two local lemmas about `LEN` let the record's shape
    test meet `%GET-FIELD`'s `ALISTP`: `(+ c (len x)) = d` as `(len x) =
    d-c`, and `(len x) = 1` as a cons whose `cdr` is an atom. Without them
    each proof failed in 6 s; with them `CONTEXT->RETURN` takes 1.2 s and
    `FRAME->MODULE` 0.04 s.
  - It prints `753 record reads by FTY accessor, 87 left as %GET-FIELD`.

## Measured

| | S3b | S4 |
|---|---:|---:|
| record reads by accessor | 0 | 753 |
| `%GET-FIELD` left | 840 | 87 |
| non-blank lines (parts) | 93,820 | 94,349 |
| `:guards` / `:logic` / `:program` | 786 / 1,161 / 132 | 760 / 1,187 / 132 |
| certification from scratch (`-j 4`) | 12 min 14 s, 12 min 36 s | 13 min 16 s |

- The extra 529 lines are the bridge theorems.
- `2_0-validation_contexts` takes 28.3 s (8.6 s at S3b). `CONTEXT`'s
  bridge (13 fields) takes 19.3 s of it.
- `4_3-execution_instructions` took 305.1 s (294.5 s at S3b). The rest is
  within a few seconds of S3b.

## Findings

1. **Binder types are enough.** The IL's expressions carry no types, but
   the binders do: every typing rule binds `C : context`, every execution
   rule `z : state`. A def's declared result type, followed through
   `$FOF` and the like, covers the functions on records (`$local`,
   `$with_*` reads). Of the 840 reads, 753 resolve.
2. **26 functions lose verified guards**: module allocation and
   instantiation (`$ALLOCFUNC`, `$ALLOCTABLES`, `$MODULEINST`, …),
   closures and instantiation of types (`$CLOS_DEFTYPE`,
   `$INST_VALTYPE`, …) and `DEFTYPE_SUB/R-REFL`
   (`data/T3-fty-accessors/modes.txt`). FTY accessors have the record's
   recognizer as guard. A function without a guard calls them on a value
   it doesn't know is a record, so its guards can't verify. Guards on the
   functions' formals from their declared types (S3c) would bring them
   back. The accessors, called on such values, still run in logic mode.
3. **The tests' records satisfy the FTY recognizers.** The typing test
   builds its context by hand and checks it with `CONTEXT-P`. All 24 cases
   give V8's verdict through the accessors, so the context is a
   `context-p` value, as it must be for the accessors to read its fields.
   The official test suite (S5) will exercise many more records, built by
   the semantics itself.
4. **Instructions in typing rules: dropped** (user decision 2026-12-08). The plan's S4 also names
   "typing rules on an instruction". In the idiom output a typing rule
   already takes its instruction apart by a `case-match` pattern
   (`(:LOCAL.SET X)`), one rule per instruction. An FTY form would test the
   kind and call `(instr-local.set->x i)`. T2 measured such heads at 10–15
   lines against 6 for the pattern (T2-fty-rules), so it would make the
   rules longer. The user decided to drop it, for four reasons:
   - patterns are shorter (T2's measurement above);
   - `case-match` checks `consp` before each `car`/`cdr`, so a pattern is
     guard-safe on any input, while an accessor carries an `instr-p` guard,
     the cause of finding 2's losses and a cost for S3c;
   - a pattern checks exactly what the literal translation checks, while
     the FTY form would add an `instr-p` test;
   - the generator writes everything, so accessors can be added later if
     a proof needs them.

   The disadvantages weighed:
   - proofs about typing rules see `car`/`cdr` structure, not
     `instr-kind` (cheap so far: S3's body proofs took hundredths of a
     second);
   - the rules spell out tags, which only matters to hand-written code;
   - records and instructions are taken apart two ways.

   Per-kind dispatch (a `case` on the tag) is a separate T3 item and
   needs no FTY.

## Not done

- Accessors on instructions: dropped (finding 4).
- Record updates by FTY (`change-context`): updates keep `%PUT-FIELD`.
- Shapes of computed values (`%T572` in `Instr_ok/local.set`, now
  `(NTH X (CONTEXT->LOCALS C^U))` followed by `TRUE-LISTP`/`LEN` tests):
  the T3 item "shape checks spelled out … not yet for computed values".
- Determinism of the S4 output was not rerun (S3b's two runs were
  identical; S4 adds no hash or order dependence).

## Data

`data/T3-fty-accessors/`:

- `accessor-diff.py`, `accessor-diff.txt`: S3b's output against S4's with
  accessors mapped back.
- `modes.txt`: the 26 functions whose guards changed.
- `times.txt`: certification per book.
- `sem-tests/run.sh`, `sem-tests/results.txt`: the 3.0 test books run
  against the idiom output.

To reproduce, from `translate/` in `nix develop ..`:

1. `make gen SPEC=3.0`, then `make gen SPEC=3.0 STYLE=idiom`;
2. `$CERT gen/wasm-3.0-idiom/wasm3`;
3. from `tests/sem-3.0/`: `sh ../../../plan/wasm3-translation-refactor/notes/data/T3-fty-accessors/sem-tests/run.sh`;
4. the modes as in T3-fty-guards (`data/T3-fty-guards/modes-idiom.lsp`);
5. regenerate S3b's output at `975f86d` (with today's output linked for
   witnesses), then `python3 accessor-diff.py <S3b dir> gen/wasm-3.0-idiom`.
