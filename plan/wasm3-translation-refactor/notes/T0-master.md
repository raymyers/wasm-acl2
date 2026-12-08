# The whole repository under ACL2 master

- Feeds plan item: T0 (certify the whole repository under `acl2-next`: `make
  all`, `make -C translate check-3.0`, `make -C engine check`, `make -C demo
  check`; record any differences)
- Date: 2026-12-08
- Repo commit: `ceb31f5` (the gates ran in worktrees at this commit); the two
  fixes below are in the commit that adds this note
- Status: final

## Summary

Every gate passes under ACL2 master (`fa78e6b`) after two fixes:
`acl2-next` now certifies every system book the repository includes (it had 7),
and the demo's JSCL shim defines `ACL2::COERCE`, which ACL2 8.8 split from
`COMMON-LISP::COERCE`. Results match 8.7 exactly. Wall time: `make all` 9 s
under 8.7, 20 s under master; `check-3.0` 304 s and 325 s; the engine 1195 s
and 1257 s. Nothing found blocks making master the default.

## Findings

### 1. `acl2-next` lacked most of the repository's system books

`acl2-next` replaced the scraped `systemBooks` list with 7 books (arithmetic,
`std/lists/take`, `nthcdr`, `bstar`, `define`, FTY), enough for
`translate/gen/wasm-3.0` and `translate/idiom`. The 1.0 books include
`kestrel/wasm/portcullis`, the `kestrel/bv` and `kestrel/floats` books,
`std/util/defaggregate` and `ihs/logops-lemmas`, which were not certified in
its store. `make all` cannot certify them in the read-only store.

Fix (`flake.nix`): `acl2-next` certifies `systemBooks` plus the books of
`translate/`, `engine/` and `translate/idiom`, and FTY. Its build took 3 min
45 s (2 min 12 s of it books). The 8.7 package is unchanged (same store path).

### 2. `ACL2::COERCE` is no longer `COMMON-LISP::COERCE` (demo)

Under master, `make -C demo check` failed at `host` (W4):
`Undefined function ACL2::COERCE` (`data/T0-master/demo-master-before-fix.txt`).
ACL2's `note-8-8`: `abs`, `code-char`, `coerce`, `expt` and `signum` are no
longer imported from `COMMON-LISP` into `"ACL2"`; the ACL2 versions check
their arguments. Checked in a session: `(symbol-package-name 'coerce)` is
`"COMMON-LISP"` under 8.7 and `"ACL2"` under master.

The extractor already prints `abs`, `signum` and `expt` as `ACL2::` (its
`+SHADOWED+` list) and characters as `COMMON-LISP::CODE-CHAR`, and the shim
defines those three. `COERCE` was the only new name in the extractor's list of
ACL2 functions the shim must provide. One call site: `STR-BYTES` in the
conformance driver (`translate/tests/spec/t7-lib-3.0.lisp`).

Fix (`demo/shim/acl2.lisp`): `acl2::coerce` for `'list` of a string and
`'string` of a character list, as in `axioms.lisp`; anything else signals an
error, as for the shim's other guard violations. Under 8.7 the extracted code
still calls `COMMON-LISP::COERCE`, so the new function is unused there. The
demo gate passes under both (`data/T0-master/results-*.txt`).

A first version used `sym=` and `proper-p`, helpers of the extractor, not of
the shim; it compiled with a warning and failed at run time under master.

### 3. Results: identical

| Gate | 8.7 | master |
|---|---|---|
| `make all` | exit 0, 9 s | exit 0, 20 s |
| `make -C translate check` | exit 0, 64 s | exit 0, 75 s |
| `make -C translate check-3.0` | exit 0, 304 s | exit 0, 325 s |
| `make -C engine check` | exit 0, 1195 s | exit 0, 1257 s |
| `make -C demo check` | exit 0, 69 s | exit 0, 69 s (with fix 2) |

`check-3.0` prints the same lines under both: T3 numerics 8724 of 8724, SIMD
1008 of 1008 (full profile 480 of 480), builtins 26 of 26, T5 46 of 46, T6 24
of 24, stubs 0, `MODES-MATCH-MANIFEST` (so no function changed defun-mode).
The engine: 36 books, no `skip-proofs`, no `defaxiom`. The demo: 119 of 119
shim unit tests, conformance 6896 of 6896 commands, every W5, W6 and W8 check
passing. The two results files differ only in two millisecond timings.

ACL2's own spec-test-3 results for the demo's 12 scripts (regenerated under
each version, see 5): the 11 of `conformance-quick` are identical apart from
the banner, store paths and timings (`data/T0-master/spec-results-i32.diff`).

### 4. Timing

Sum of the per-book times cert.pl reports (`data/T0-master/book-times.txt`):

| Gate | books | 8.7 | master |
|---|---|---|---|
| `make all` | 45 | 38 s | 121 s |
| `translate check` | 36 | 73 s | 91 s |
| `check-3.0` | 33 | 310 s | 335 s |
| `engine check` | 37 | 1408 s | 1485 s |

Small books take about 1.6 s longer each under master (0.7 s against 2.3 s in
`make all`), so the 1.0 tree, made of small books, is 3 times slower in sum;
the large books of `check-3.0` and the engine are 5 to 8 % slower. ACL2's
startup (0.2 s) and `(include-book "top")` (0.5 s against 0.6 s) are about
equal; for `tests/test-spot-check`, ACL2 reports 0.33 s real under 8.7 and
0.79 s real (0.41 s run time) under master. Where the rest goes was not
investigated.

### 5. Local data: `results-3.0` was stale (not a master issue)

The demo gate failed under 8.7 too, at the first try: `conformance-quick`
reported DISAGREEMENT. The cause is local and untracked:
`translate/tests/spec/results-3.0/` (ACL2's results, dated 2026-11-15) predate
`data-3.0/` (2026-11-16), whose scripts no longer have the skipped
malformed-text commands that the old results list. After regenerating the
results of the 12 demo scripts (`run-gates.sh ... spec-results`, 10 min), the
demo gate passes. The main tree's `results-3.0` is still the stale copy:
`make -C translate spec SPEC=3.0` (or the `spec-results` gate of
`run-gates.sh`) brings it up to date.

### 6. `call_indirect` (no gate runs it)

The demo Makefile notes that ACL2 does not finish `call_indirect` in the
600 s limit. Under 8.7: 76 commands, all `:OK`, then killed (exit 137), as in
the 2026-11-15 result. Under master: 72 commands, all `:OK`, then
`fatal error encountered in SBCL ... Can't handle sig11 in non-lisp thread`,
and the session hung until the timeout (exit 124)
(`data/T0-master/spec-results-call_indirect.diff`). One run each; not
investigated.

## Open questions

- Why small books certify about 1.6 s slower under master (4).
- Whether the SBCL crash under master on `call_indirect` (6) recurs, and
  whether a full `make -C translate spec SPEC=3.0` shows it elsewhere.

## Data

`data/T0-master/`:

- `run-gates.sh`: runs the gates in a worktree with a given ACL2, timing each
  (`sh run-gates.sh <worktree> <acl2 store path> <log dir> [gate ...]`, inside
  `nix develop`). The worktrees were `git worktree add --detach <dir> ceb31f5`
  with `translate/tests/spec/{data,data-3.0,results-3.0}` copied in (not
  checked in) and the shim of this commit; JOBS=8.
- `gates.txt`: exit status and wall time of every run, in order.
- `results-87.txt`, `results-master.txt`: the result lines of `check-3.0`, the
  engine and the demo.
- `book-times.txt`, from `compare-times.sh <8.7 logs> <master logs>`.
- `demo-master-before-fix.txt`, `spec-results-*.diff`.
