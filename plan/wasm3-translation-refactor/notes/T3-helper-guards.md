# Guards for helpers and list types where a signature lacks one

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S3d
  (win back S3c's 63 losses)
- Date: 2026-12-09
- Repo commit: `94e9024` plus the commit that adds this note
- Status: final. The user decided option 2 for the losses that remain
  (finding 3, "Decision for the user"). The second pass is
  [T3-guard-t-first](T3-guard-t-first.md): all 52 back, kept

## Summary

S3c gave signature guards to relation, rule and def functions. It lost
verified guards on 63 functions that had them at S4, because a callee's
verified guard blocks callers that cannot establish it (T3-rule-guards
finding 4). S3d adds the two remedies the plan names:

- **Helper guards.** The compiler records the formal types of the
  iteration helpers (`F/ITERn`, `F/ALLn`, `F/MAPn`, `F/UPTOn`) from the
  rule's or clause's binders:
  - a list the helper walks takes its domain's type (`ft*` bound as
    `(iter (var "fieldtype") list)`);
  - a free variable passed on takes its binder's type;
  - an element variable inside an iteration takes the element type, for
    nested helpers;
  - an `UPTO` counter is a `nat`.

  ```lisp
  (DEFUN $SUBST_COMPTYPE/ITER1 (%L0 TV-STAR TU-STAR)
    (DECLARE (IGNORABLE %L0 TV-STAR TU-STAR))
    (DECLARE (XARGS :GUARD (AND (FIELDTYPE-LIST-P %L0)
                                (TYPEVAR-LIST-P TV-STAR)
                                (TYPEUSE-LIST-P TU-STAR))))
    ...)
  ```
- **Guard `T` first for helpers.** A helper's guard is a means, not part
  of the spec. An event whose guarded defuns are all helpers goes out as
  `(%TRY-GUARDED-T 20 ev :HELPER)`. It first admits the event without the
  guard and verifies guard `T`, which asks nothing of the callers. Only
  then does it try the event with its guard, and after that the fallback.
  Without this order, a helper that verifies with guard `T` would put new
  obligations on its callers. A mutual recursion that also holds
  signature functions keeps S3c's order.
- **List types the guards need.** FTY lists were made only for field
  types. Now `X-LIST` is also made, after `X`'s unit, for each `X*` that
  a function's recorded formal types name. That gives 17 more lists,
  among them `TYPEVAR-LIST`, `FIELDTYPE-LIST` and `COMPTYPE-LIST`.

Measured (from-scratch certification of both outputs in the same run):

| | S4 | S3c | S3d |
|---|---:|---:|---:|
| functions with a guard (signature or formals) | 0 | 1,189 | 1,472 |
| of those, helpers | – | – | 283 (254 in helper-only events) |
| `:guards` / `:logic` / `:program` | 760 / 1,187 / 132 | 784 / 1,163 / 132 | 811 / 1,136 / 132 |
| certification, `-j 4` | 12 min 34 s (S3c's run) | 18 min 6 s | 21 min 30 s |

- **Modes against S3c** (`data/T3-helper-guards/modes-vs-s3c.txt`): 29
  functions change. 28 gain verified guards and 1 loses them
  (`$SUBST_ALL_MEMTYPE`, finding 4). Program mode is unchanged. No
  function changes defun-mode other than between `:guards` and `:logic`.
- **Against S4** (`modes-vs-s4.txt`): of S3c's 63 losses, 12 are won back:
  the helpers `$FREE_INSTR/ITER7`, `/ITER10`, `$FREE_MODULE/ITER20`,
  `$VCVTOP__/ITER13`, `INSTR_OK/ITER326`, `/ITER405`,
  `INSTR_OK/OUT2/ITER64`, `/ITER98`, `STEP/ITER62`, `STEP_PURE/ITER311`,
  `STEP_READ/SPLIT/UPTO625`, `STEP_READ/UPTO893`. With the new loss of
  finding 4, 52 remain (findings 3–5). Net against S4: 103 gained, 52 lost.
- **New gains, verified neither at S4 nor at S3c**: 16, all helpers but
  two (`$ALLOCEXPORTS`, `INSTR_OK/R-VSHUFFLE`): `EXPR_CONST/ALL0`,
  `SUBTYPE_OK/ALL4`, `/ALL5`, `INSTR_OK/ALL74`, `$ROLLRT/ITER2`, …
- **Tests**: the 3.0 test books run against the idiom output give the
  same results as before: builtins 26/26, subtyping 46/46, instruction
  typing 24/24 (with V8). No guard violation.
- **Gates**: `make check` and `make check-3.0` pass with unchanged
  results. Today's 3.0 output is byte-identical (the checksum of its 30
  files), so the engine check is not needed.
- **Hypotheses**: none added. The helper guards are the types of the
  rule's binders.

## How

- **Compiler** (`compile.lisp`, style `:idiom` only for what it records):
  - `cx :var-ftypes`: each binder's full IL type, set per rule and per
    clause next to S4's `:var-types`. Inside an iteration it is extended
    with the element variables, and restored after the body.
  - `record-helper-types` stores the helper's formal types under its name
    in `:fn-types`, as for defs, and its name in `:helper-fns`. This
    happens in `citer` (`/ITER`), in both counted premise iterations
    (`/UPTO`), and in the list premise iterations with and without
    outputs (`/MAP`, `/ALL`).
  - Not covered: `/SEARCH` (its free variables are terms, not IL names),
    `/SOME`, `/MATCH`, `/PREFIX`, `/REP`, and recognizer helpers (a
    recognizer must accept any value).
- **`fty-idiom`** (`fty.lisp`): `fn-types-list-ids` collects the `X` of
  every `X*` in `:fn-types`; `wanted-lists` adds those lists at the end
  of `X`'s unit when no field has made them. The guards themselves come
  from S3c's `guarded-parts`, unchanged.
- **Writer** (`emit.lisp`): `wrap-try-logic` takes the helper names. An
  event whose guarded defuns are all helpers gets `:HELPER`.
- **Runtime** (`rt/builtins-3.0.lisp`): `%TRY-GUARDED-T` takes an
  optional `helper` argument, which adds the guard-`T` attempt first.
  It is an argument rather than a new macro because each name rt defines
  is imported by the outputs' packages. A new rt name changed today's
  `package.lsp` (tried, then undone), and with it today's output.

## Findings

1. **Helpers were the cheap part.** 416 helpers get recorded types and
   283 a guard (the rest have no typed formal). Half of the 63 losses
   were helpers, but most of those are lost again through their callees
   (finding 3).
2. **Guard `T` first matters.** Without it, a helper that verified with
   guard `T` at S4 and now verifies with a typed guard would block its
   callers again. The order costs one more attempt per helper whose
   guard-`T` attempt fails.
3. **The `$SUBST` family is blocked by `list(X)`, not by missing types.**
   40 of the 52 functions still lost are the type-substitution clique
   (`$SUBST_TYPEUSE` … `$SUBST_DEFTYPE`, 15 functions with its helpers),
   the `$SUBST_*` defs above it, `$SUBST_ALL_*` (one of them is finding
   4), and through them `$ALLOCMODULE/ITER43 …63`, `$CLOS_DEFTYPES` and
   `$UNROLLRT` with its helper.
   Probed in an ACL2 session on part `1_2` (S3d output):
   - The clique's guarded attempt fails at **termination**, before the
     guards. `%TRY-GUARDED-T` tries the guarded version only as the plain
     logic version, while this clique is admitted by the `gz` alternative.
     The S3c note listed this as not done.
   - With the `gz` version and the guards, the guard proof stops at
     `comptype`'s `FUNC` case:
     `(implies (and (comptype-p a) (equal (car a) :func%->%) …) (valtype-list-p (caddr a)))`.
     That is not true. `resulttype` is `list(valtype)`, and the
     generated `LIST-P` checks only `true-listp` and the length, because
     the translator does not check type parameters. So `comptype-p`
     accepts a `FUNC` type whose results are not `valtype`s, and the
     clique's calls of `$SUBST_VALTYPE` on them cannot be guarded with
     `valtype-p`.
   - The clique's guard-`T` fallback is blocked by its callees' verified
     signature guards: `$SUBST_TYPEVAR` needs `typeuse-list-p` of an
     argument the clique knows only to be a `true-listp`. With the guards
     of `$SUBST_TYPEVAR`, `_NUMTYPE`, `_VECTYPE` and `_PACKTYPE` removed,
     the next blocker is `$MINUS_RECS` (`typevar-list-p`). Removing
     guards one callee at a time does not converge.
4. **A new list type can create a loss.** `$SUBST_ALL_MEMTYPE` lost its
   verified guard. `$SUBST_MEMTYPE`'s `typevar*` formal now has a
   conjunct (`TYPEVAR-LIST-P`), and the caller passes a computed list
   `((:_IDX i) …)` that it cannot prove to be one (each `i` would need to
   be a `typeidx`).
5. **The other 12 losses** were not probed: `$UNPACKSHAPE`,
   `$FREE_SHAPE`, `$FREE_MEM`, `$FREE_MEMTYPE`, `$FREE_MODULE/ITER14`,
   `Instr_ok/vsplat` and its `OUT2` variant, `Step_pure/testop`,
   `VBINOP_-P`, `INSTR_OK/ALL339`, `INSTR_OK/OUT2/ALL72`,
   `STEP_READ/ALL808`.
6. **Time.** 21 min 30 s against 18 min 6 s for S3c, in the same run.
   Most of it is `4_3`: 716.1 s against 574.8 s, from failed attempts on
   helpers (guard `T`, then guarded, each up to 20 s). `4_4` takes 84.8 s
   against 62.3 s.

## Cross-check of the helper types (2026-12-09, Claude Fable 5.2)

A review of the first pass, asked for by the user: a wrong guard type
shows in no gate, only as a guard that does not verify.

- **The guards of the output are right.** `check-helper-guards`
  (`il2acl2/fty.lisp`, run by `fty-idiom` in every
  `make gen SPEC=3.0 STYLE=idiom`) derives each helper's guard types
  again from the IL, without the compiler's map of variable types: a
  free variable from the binder of its name, a walked list from the
  variable at the call site, an element from its domain's binder. It
  shares with the compiler only a variable's symbol (`var-sym`) and a
  type's recognizer (`guard-conjunct`). Result, in `gen.log`: of 434
  conjuncts, 415 agree, 10 are counters, 2 are ambiguous, 7 are not
  checked, none mismatches.
  - Ambiguous: the binders are pooled per def or relation, not per rule,
    and the name has several types there (`sh` in `Instr_ok`: `bshape`,
    `ishape`, `shape`). Read by hand: `sh` in `Instr_ok/vshuffle` is a
    `bshape`, as its guard says.
  - Not checked: a formal of the parent passed on (`%A2` of
    `MODULE_OK/W`, a `context`), which has no binder name.
  - A mismatch fails the generation (`il2acl2 FTY phase FAILED`, the
    helpers listed with the expected conjuncts). Tried: with the types of
    the free variables reversed in the compiler (`var-ftypes`), the
    generation fails and lists the helpers (`$SUBST_...`: `TV-STAR`
    expected `TYPEVAR-LIST-P`); restored afterwards.
  - It was first written in Python on the generated text (same totals:
    407 agree, 10 ambiguous by its looser name matching); the dev shell
    has no `python3`, so it was rewritten in the translator and the
    script dropped.
- **Read and found sound**: the recorded types line up with the formals
  at the five sites; `%FUEL` and the relation formals added later come
  after the typed formals; `:var-ftypes` is restored on every path;
  variants on demand are compiled later, not inside a rule.
- **Four gaps closed** (`compile.lisp`). None changed the output: the
  idiom output after the fixes is byte-identical (checksum of its 29
  files), so its certification and tests stand.
  1. *Types left over.* `:var-ftypes`, and S4's `:var-types`, were set
     only per rule and per clause. A grammar production or a type's
     premises looked names up in the map of the last rule or clause
     compiled. For `:var-types` a hit would choose an FTY accessor, which
     changes the value off-type. Now `cmember` and `cgram-members` clear
     both. In the IL one name collides today (`Bcomptype`'s `t_1*`,
     `t_2*` after `invoke`, same type, no helper made), found by a scan of the
     IL for iteration variables that the last rule or clause also binds.
  2. *Element variables that did not shadow.* An element whose domain
     has no known type, and every element of a `?` iteration, left an
     outer variable of the same name typed. Now `elt-ftype-binds` binds
     such an element to `nil`, and both `?` iterations bind their
     elements to `nil` (`untyped-binds`). No case in the IL today (a scan for an
     untyped element named as a binder of its rule or clause finds none).
  3. *Type parameters.* A binder typed with a def's type parameter
     (`X*`) kept its type, where S3c's `param-types` drops it. It was
     harmless only because no syntax type is named `X`. Now
     `var-ftypes-of` gives `nil` for a type that mentions a `(typ "X")`
     binder.
  4. *Attempts mixed.* The last branch of `crel-partial` (no mode works
     for every rule) emits the defuns of the first attempt with the
     `:fn-types` of the third, where a helper name can mean another
     helper. Now `drop-helper-types` removes the recorded types of the
     helpers it emits there, so they get no guard. 3.0 has no stub, so
     the branch is not taken and the fix is not exercised by any output.
- **For the second pass**: with guard `T` first everywhere a wrong guard
  shows even less (only where guard `T` fails and the wrong guard
  verifies). The check now runs in every idiom generation, so nothing is
  to be remembered.
- **Gates**: `make check` and `make check-3.0` pass with the four fixes
  (26/26, 8724/8724, 1008/1008, 46/46, 24/24; stubs 0); today's 3.0
  output is byte-identical (30 files), and so is the idiom output (29
  files), so its certification, modes and tests are those of the first
  pass. The check itself is only in `fty.lisp`, which today's output
  does not load.

## Decision for the user

How to go on with the 40 losses of finding 3 (and the cost of finding 6)?

1. **Check `list(X)`'s elements** in the generated recognizers (the type
   argument of `LIST-P` and the other parameterized types). This would
   make the guarded `$SUBST` clique provable, once `%TRY-GUARDED-T` also
   tries the `gz` version with the guard. It makes the recognizers
   stricter: a rule would then reject a list of ill-typed elements that
   the literal translation accepts. It is a semantics change, like the
   open "Strictness" decision. Today's output could stay as it is
   (idiom style only).
2. **Guard `T` first for every function**, not only helpers. A signature
   guard would then be kept only where guard `T` does not verify. This
   changes no semantics and asks nothing of callers. But it drops many of
   S3c's 414 kept signature guards from the logic (they stay in the text),
   and it costs one more attempt per function. Not measured: whether the
   `$SUBST` clique then verifies (every callee down to `$MINUS_RECS`
   would have to verify with guard `T`).
3. **Accept** the 52 remaining losses: `:guards` 811 against 760 at S4
   (net +51) and 784 at S3c. Then go on to S5.

Recommendation: 2, measured before it is kept, because it changes no
semantics. If its cost or its effect on the kept guards is too much,
then 3.

**Decided by the user (2026-12-09): option 2**, measured before it is
kept; else 3. Plan: S3d second pass.

## Data

`data/T3-helper-guards/`:

- `helpers.py`, `helpers.txt`: the 254 helpers in helper-only events
  (`(%TRY-GUARDED-T … :HELPER)`), from `translate/`:
  `python3 helpers.py gen/wasm-3.0-idiom`.
- `guarded.txt`: the 1,472 functions with a guard (S3c's `guarded.py`).
- `modes-s3d.lsp`: the defun-modes of S3d's idiom output, function by
  function. `modes-vs-s3c.txt` and `modes-vs-s4.txt` compare it with
  `T3-rule-guards/modes-s3c.lsp` and `modes-s4.lsp` (`modes-diff.py`).
- `times.txt`: certification per book, S3c against S3d.

To reproduce, from `translate/` in `nix develop ..`: as in
T3-rule-guards "Data" (generate, remove the certificates, certify
`gen/wasm-3.0-idiom/wasm3`, collect the modes with
`data/T3-fty-guards/modes-idiom.lsp`, diff). The probe of finding 3:
include `1_1-syntax_values` after `cert.acl2`, `ld` part `1_2` up to the
`$SUBST_TYPEUSE` clique (with `:ld-error-action :continue`, since its
`include-book` line is relative), then submit
`(%gz-version <the clique>)` and `(verify-guards $subst_typeuse)`.
