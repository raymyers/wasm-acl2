# The idiom output on the official test suite

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S5
  (certify the new output and run the official test suite on it); feeds
  the test-suite item of T3 and T4
- Date: 2026-12-09
- Repo commit: `e422768` plus the commit that adds this note
- Status: final

## Summary

`make -C translate spec SPEC=3.0 STYLE=idiom` runs spec-test-3 on the
idiom output (`gen/wasm-3.0-idiom/`, package `W3S`) with the same driver
as today's output. Today's output was run again right after it, under
the same ACL2 (master `fa78e6b`), as the baseline. **The two runs give
the same result for every command they both ran**: 257 of 258 scripts are
identical command by command, and the 258th (`call_indirect`) differs only
in where the script's 3,600 s limit cut it off. Every counted failure in
both runs is the same six actions running out of their 900 s CPU budget.
The idiom output takes 3.8 s longer to load; once loaded it runs as fast
as today's output, or faster on long-running scripts (`memory_fill` 12%,
`return_call_indirect` 9%, where it also passes `odd 300003` within the
CPU budget when run alone).

## 1. Certification

The idiom output at `e422768` is the one T3-guard-t-first measured:
generated and certified from scratch in 27 min 59 s. Before the run,
`make gen SPEC=3.0 STYLE=idiom` regenerated it into place (14.7 s); all
generated files were byte-identical to the certified ones. The original
files, with their timestamps, were then put back, and `cert.pl` found
both outputs up to date.

## 2. Running the driver on the idiom output

- `make spec SPEC=3.0 STYLE=idiom` writes `tests/spec/t7-lib-3.0-idiom.lisp`
  and `.acl2` from today's driver by `sed` (not checked in, gitignored):
  - package `W3S` in place of `W3T`;
  - `gen/wasm-3.0-idiom/` in place of `gen/wasm-3.0/`;
  - the helper `REF-KIND` renamed `GOT-REF-KIND`.

  The Makefile checks that each substitution happened. It then certifies
  the driver (6.6 s) and runs `run-all-3.0.sh … idiom`. That script takes
  an optional fourth argument, `idiom`, which selects the package, the
  driver and the results directory `results-3.0-idiom/`. Without it, the
  script does what it did before (the baseline run below used it so).
- **Name clash (for T4)**: FTY's type `ref` defines a macro `REF-KIND` in
  `W3S`, and the driver defines a function `REF-KIND`. Of the driver's 47
  names, this is the only one that `W3S` already defines (checked in an
  ACL2 session: each name's `absolute-event-number` after including the
  idiom output). Today's driver keeps the name because
  `demo/extract/run.sh` names the helper. A switch-over (T4) has to rename
  it in the driver and the demo's extractor list, or keep the `sed`.
- Every other name the driver uses (`STEP`, `$INSTANTIATE`, `$INVOKE`,
  `GRAM/BMODULE`, `MODULE_OK`, `%GET-FIELD`, `%BITSF`, `%FBITS`) exists in
  `W3S` and works on the same data: the FTY types use `:layout :list`, so
  values, configurations and records have the shapes of today's.

## 3. Results

Both runs: 8 sessions at a time, 3,600 s per script, one after the other
on the same machine (`data/T3-conformance/TOTAL-*.txt`, `SUMMARY-*.txt`,
`FAILKINDS-*.txt`):

| | today's output | idiom output |
|---|---:|---:|
| commands passed / counted | 63,937 / 63,949 | 63,935 / 63,946 |
| `assert_return` | 52,700 / 52,706 | 52,698 / 52,704 |
| `assert_trap` | 4,925 / 4,925 | 4,925 / 4,925 |
| `assert_invalid` | 2,708 / 2,708 | 2,708 / 2,708 |
| `module` | 2,263 / 2,263 | 2,263 / 2,263 |
| `assert_malformed` (binary) | 710 / 710 | 710 / 710 |
| `action` | 359 / 359 | 359 / 359 |
| `assert_unlinkable` | 200 / 200 | 200 / 200 |
| `assert_uninstantiable` | 54 / 54 | 54 / 54 |
| `assert_exception` | 18 / 18 | 18 / 18 |
| commands that aborted (CRASH) | 6 | 5 |
| `assert_return` + `assert_trap` outside `gc/` | **57,044 / 57,050** | **57,042 / 57,048** |
| scripts done / timeout / crashed | 257 / 0 / 1 | 257 / 1 / 0 |
| wall time | 60 min 45 s | 60 min 36 s |
| CPU time (user) | 12,604 s | 16,408 s |

- **Command by command** (`data/T3-conformance/compare.sh`, output in
  `compare.txt`): for each script, the sequence of `T7-TRY`, `T7-CMD`
  (kind, pass) and `T7-FAILKIND` lines. 257 scripts are identical. In
  `call_indirect`, the idiom run stops after 87 commands and today's after
  90. The first 87 are identical.
- **The failures are the same six in both runs**, all `:TIME` (an
  action's 900 s CPU budget): `fib 20` and `odd 200` in `call`, `fib-i64`,
  `fib-i32` and `fib-f32` of 20 in `call_indirect`, `odd 300003` in
  `return_call_indirect`. They are deep recursions, where a step costs
  the square of the depth (`t7-lib-3.0.lisp`).
- **`call_indirect` is cut off at the script limit in both runs.** Today's
  is killed (exit 137); the idiom run's SBCL reports `Can't handle sig11
  in non-lisp thread` and the session ends at the timeout (exit 124). That
  is the crash T0-master §6 saw under master with today's output, so it
  recurs; it is not specific to the idiom output.
- **Against the last full run under 8.7** (suite-fixes, 2026-11-16, at
  `plan/wasm3-translation/notes/data/suite-fixes-2026-11-16/`: 64,005 of
  64,018, `call_indirect` done with 159 commands): both runs here count 69
  to 72 fewer commands. The difference is the end of `call_indirect`, which
  no longer finishes in 3,600 s under master. The two runs here count no
  other difference against it. (8.7's outer total also differs by 2
  `module`s and 24 `assert_invalid`s, all in the unrun end of
  `call_indirect`.)
- The M4 numbers the plan cites (60,447 of 61,193) are from before M7
  (`Module_ok`) and the suite fixes. The baseline is today's output in the
  same run, above.

## 4. Speed

Scripts timed one at a time on both outputs (`data/T3-conformance/time-scripts.sh`,
`time-scripts.txt`; `none` has no data and measures loading):

| script | today real (s) | idiom real (s) | idiom − today |
|---|---:|---:|---:|
| `none` (load only) | 2.05 | 5.84 | +3.79 |
| `i32` | 2.10 | 5.86 | +3.76 |
| `f64` | 2.25 | 6.10 | +3.85 |
| `br_table` | 5.18 | 8.99 | +3.81 |
| `fac` | 4.14 | 7.87 | +3.73 |
| `float_exprs` | 4.01 | 7.51 | +3.50 |
| `left-to-right` | 3.51 | 7.23 | +3.72 |
| `simd--simd_f32x4_arith` | 2.23 | 5.94 | +3.71 |
| `bulk-memory--memory_fill` | 185.34 | 163.07 | **−22.27** |
| `gc--br_on_cast` | 2.17 | 5.92 | +3.75 |

(all ten in `time-scripts.txt`; every script passed the same commands on
both outputs.)

- Loading the idiom output (its books and the FTY types) takes 3.8 s
  longer. After that, the scripts run in the same time to within about
  0.3 s, and the long one (`memory_fill`) is 12% faster on the idiom output.
- Load time explains about 980 s of the 3,804 s CPU difference of the
  full runs (3.8 s × 258 sessions). The rest is in the scripts that run
  until a limit (CPU budgets of 900 s, the script limit), whose CPU time
  depends on the limits and on how busy the machine is, not on the
  output's speed. Timed alone, `return_call_indirect` is faster on the
  idiom output (§5).

## 5. `return_call_indirect` alone

Both outputs at the same time, one session each, with no suite run going
(a short `make -C translate check` ran meanwhile; `time-scripts.txt`, last
two lines):

| | today's output | idiom output |
|---|---:|---:|
| commands passed | 71 / 72 | **72 / 72** |
| real / user | 2,330.9 / 2,328.3 s | 2,123.9 / 2,122.1 s |

- On the idiom output `odd 300003` finishes within its 900 s CPU budget;
  on today's it does not (`:TIME`, as in both full runs). The idiom
  output is about 9% faster on this script overall, even though one
  more action runs to the end.
- In the full runs (8 sessions at a time) neither output finished `odd
  300003`. So whether the action passes depends on the machine's load:
  the result of the suite at a deep recursion is a property of the time
  budget, not of the output.
- So the idiom output is not slower at running WebAssembly; the extra CPU
  of its full run is not explained by these measurements beyond the
  3.8 s per session of loading. One full run each; not investigated
  further.

## Open questions

- The SBCL `sig11` crash on `call_indirect` under master (T0-master §6)
  recurs, here with the idiom output; not investigated.
- `call_indirect` no longer finishes within 3,600 s under master (it did
  under 8.7). The step budgets were not raised: same limits for both
  outputs.

## Data

`data/T3-conformance/`, made at `e422768` with this commit's Makefile and
`run-all-3.0.sh`:

- `TOTAL-{today,idiom}.txt`, `SUMMARY-{today,idiom}.txt`,
  `FAILKINDS-{today,idiom}.txt`: from `make -C translate spec SPEC=3.0`
  and `make -C translate spec SPEC=3.0 STYLE=idiom` (in the dev shell),
  `tests/spec/results-3.0{,-idiom}/`.
- `compare.sh`, `compare.txt`: the command-by-command comparison
  (`sh compare.sh results-3.0 results-3.0-idiom` from `tests/spec/`).
- `time-scripts.sh`, `time-scripts.txt`: the single-script timings
  (`sh time-scripts.sh NAME…` from `tests/spec/` in the dev shell; the
  `return_call_indirect` pair with `STYLES=today` and `STYLES=idiom` at
  the same time).
