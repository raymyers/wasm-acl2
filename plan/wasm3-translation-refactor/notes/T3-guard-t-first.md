# Guard `T` first for every function

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S3d
  second pass (user decision 2026-12-09, option 2 of
  [T3-helper-guards](T3-helper-guards.md) "Decision for the user")
- Date: 2026-12-09
- Repo commit: `3abb188` plus the commit that adds this note
- Status: final; kept (S3d done)

## Summary

At S3d, only helper-only events tried guard `T` first. Every other guarded
event tried its signature guard first, so a function whose signature
guard verified put that guard's obligations on all of its callers. Now
every event with a `:guard` goes out as `(%TRY-GUARDED-T 20 ev :T-FIRST)`,
which tries in this order:

1. EV without its guard, then guard `T` verified;
2. EV with its guard, verified;
3. the S3c fallback (logic without the guard, `gz`, measures, program).

So a signature guard stays in the logic only where guard `T` does not
verify. The guard is still in the generated text either way.

Measured: both outputs generated and certified from scratch, at the same
time (`-j 4` each), S3d in a worktree at `3abb188`:

| | S4 | S3d | guard `T` first |
|---|---:|---:|---:|
| `:guards` / `:logic` / `:program` | 760 / 1,187 / 132 | 811 / 1,136 / 132 | **887 / 1,060 / 132** |
| of S3c's 63 losses against S4, still lost | – | 52 | **0** |
| functions with a `:guard` in the text | 0 | 1,472 | 1,472 |
| of those, guard kept in the logic (≠ `T`) | – | 453 | **118** |
| of those, S3c's signature guards (1,189) | – | 416 | **101** |
| certification, from scratch, wall | – | 21 min 17 s | **27 min 59 s** |

- **Modes against S3d** (`data/T3-guard-t-first/modes-vs-s3d.txt`): 76
  functions gain verified guards, none lose them. Program mode is
  unchanged. 75 of them declare a guard; one doesn't (`VBINOP_-P`, which
  calls a function that now has guard `T`).
- **Against S4** (`modes-vs-s4.txt`): 127 gained, **0 lost**. All 52 of
  the losses that remained after S3d are back, among them:
  - the whole `$SUBST_*` clique and its helpers (`$SUBST_TYPEUSE` …
    `$SUBST_DEFTYPE`, `$SUBST_COMPTYPE/ITER1`);
  - `$SUBST_ALL_*` (with `$SUBST_ALL_MEMTYPE`, S3d finding 4);
  - `$ALLOCMODULE/ITER43 …63`, `$CLOS_DEFTYPES`, `$UNROLLRT` and its
    helper;
  - the 12 unprobed ones of S3d finding 5 (`$UNPACKSHAPE`, `$FREE_SHAPE`,
    `Instr_ok/vsplat`, `Step_pure/testop`, `VBINOP_-P`, …).
- **24 new gains**, verified neither at S4 nor at S3d: the `$CLOS_*` and `$INST_*` defs,
  `EXPAND`, `EXPAND_USE/R-DEFTYPE`, the `HEAPTYPE_SUB` rules on
  `array`/`func`/`struct`, `DEFTYPE_SUB/R-REFL`, `$ROLLRT/ITER1`,
  `$INSTANTIATE/ITER37`, `/ITER39`. With the 52, they make the 76.
- **Kept guards.** 352 of the 453 guards that S3d kept in the logic now verify
  as guard `T` and are dropped from it; 101 stay. 17 are kept that S3d did
  not keep. Their guard `T` fails, and their signature guard now verifies
  because their callees no longer ask for a type (`$CLOS_*`, `$INST_*`,
  `EXPAND`, `$UNROLLDT`, 4 helpers). The 118
  (`kept-new.txt`) are the functions that need their types to verify:
  arithmetic on typed fields (`$SAT_S_`, `$HALFOP`, `$MIN`), the
  `$ALLOC*` defs, some typing rules (`TYPEUSE_OK/R-REC`).
- **Time.** 27 min 59 s against 21 min 17 s (+32%). Every guarded
  function whose guard `T` attempt fails pays one more attempt, up to
  20 s:
  - `4_3`: 1,047.4 s against 713.8 s;
  - `2_3`: 61.8 s against 16.5 s (the `Instr_ok` rules);
  - `2_1`: 16.6 s against 11.0 s;
  - `3_2`: 15.5 s against 10.7 s;
  - other books within ±15% (`times.txt`).
- **Tests**: the 3.0 test books on the idiom output give the same results:
  builtins 26/26, subtyping 46/46, instruction typing 24/24 (with V8).
- **Gates**: `make check` and `make check-3.0` pass with unchanged results
  (26/26, 8724/8724, 1008/1008, 480/480, 46/46, 24/24; stubs 0). Today's
  3.0 output is byte-identical (checksum of its files
  `4ab592e6…`, before and after), so the engine check is not needed, and
  `modes-3.0.lsp` is unchanged.
- **Hypotheses**: none added. The guards are unchanged as text.
- **Same-run check**: S3d's modes from this run equal the committed
  `T3-helper-guards/modes-s3d.lsp`, with 0 changes.

## Decision: kept

The plan's rule was: keep it if it wins back losses without losing
verified functions. It does both (76 gained, 0 lost; 0 losses left
against S4), and it changes no semantics. Two costs are recorded here for
the user, who may still choose option 3:

- 352 guards leave the logic (signature guards: 416 → 101). They stay in the text, as at S3c
  for the guards that did not verify. A reader of the source sees a guard
  that the world does not hold. `kept-guards.lsp` tells which ones the
  world holds.
- About 7 minutes more certification (+32%). A prover step limit in
  place of the 20 s time limit on failed attempts (Current state, spot
  check) is the obvious remedy, not tried here.

The "`gz` with the guard" alternative (S3d finding 3) is no longer needed:
the `$SUBST` clique verifies with guard `T`.

## How

- **Writer** (`il2acl2/emit.lisp`, `wrap-try-logic`): every event with a
  guard gets `:T-FIRST`. The helper-only branch, its `helpers` argument
  and `event-guarded-names` are gone. The compiler still records
  `:helper-fns`, for their guard types and for `check-helper-guards`.
- **Runtime** (`rt/builtins-3.0.lisp`): `%TRY-GUARDED-T`'s optional
  argument is renamed `helper` → `t-first`, with the comment updated.
  The argument is a formal, not a defined name, so the packages of the
  outputs don't change.

## Data

`data/T3-guard-t-first/`:

- `modes-t-first.lsp`: the defun-modes of the new idiom output, function
  by function. `modes-vs-s3d.txt` and `modes-vs-s4.txt` compare it with
  `T3-helper-guards/modes-s3d.lsp` and `T3-rule-guards/modes-s4.lsp`
  (`T3-rule-guards/modes-diff.py`, with `T3-helper-guards/guarded.txt`).
- `kept-guards.lsp`: which functions of `T3-helper-guards/guarded.txt`
  (1,472; unchanged here) keep their guard in the logic. Its results:
  `kept-s3d.txt` (453) and `kept-new.txt` (118).
- `times.txt`: certification per book, S3d against this pass, same run.

To reproduce, from `translate/` in `nix develop ..`: `make gen SPEC=3.0`
and `make gen SPEC=3.0 STYLE=idiom`. Then remove the idiom output's
certificates and run `$CERT -j 4 gen/wasm-3.0-idiom/wasm3`. From
`tests/sem-3.0/`:

- the modes: `(assign modes-out "<file>")` followed by
  `data/T3-fty-guards/modes-idiom.lsp`, on `$ACL2`'s input;
- the kept guards: `$ACL2 < …/data/T3-guard-t-first/kept-guards.lsp`;
- the tests: `sh …/data/T3-fty-accessors/sem-tests/run.sh`.
