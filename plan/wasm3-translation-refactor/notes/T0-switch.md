# ACL2 master is the default `acl2`

- Feeds plan item: T0 (make master the default `acl2`, the MCP server and `nix
  build` included, and drop the separate package)
- Date: 2026-12-08
- Repo commit: `e121581` (the gates ran in a worktree at this commit with the
  `flake.nix` of the commit that adds this note)
- Status: final

## Summary

`packages.acl2` in `flake.nix` is now ACL2 master (`fa78e6b`, the commit
`acl2-next` pinned), with the books `acl2-next` certified (the scraped
`systemBooks`, those of `translate/`, `engine/` and `translate/idiom`, and
FTY). `acl2-next` is gone. `acl2-mcp`, the dev shell, `nix build`, the
`wasm3-demo` package and the flake checks all take `acl2`, so they all moved.
Every gate passes in the dev shell with the same results as the T0 run under
`acl2-next` ([T0-master](T0-master.md)). The engine gate takes 21 minutes
because its time is one serial chain of books, 811 s of it in five
theorems (4); that is not a master issue (it was 20 minutes under 8.7).

## Findings

### 1. The switch

One package, `acl2` (`pname` `acl2-with-wasm-books`, version
`8.7-unstable-2026-12-08`): the source, `ACL2_SNAPSHOT_INFO` and book list of
`acl2-next`, with the nixpkgs patches and `certifyBooksPhase` of the old 8.7
package. The 8.7 release is no longer built. Build: 3 min 32 s. Its banner
says `ACL2 Version 8.7+ (a development snapshot based on ACL2 Version 8.7)`,
`acl2/acl2 fa78e6b...`. The `acl2-mcp` wrapper names the new store path.

An MCP server started before the switch keeps running the old ACL2: restart
Claude Code to get the new one.

### 2. Results: identical to the `acl2-next` run

Gates in the dev shell (`ACL2` from `nix develop`), JOBS=8
(`data/T0-switch/gates.txt`):

| Gate | Result | Wall time | Under `acl2-next` (T0-master) |
|---|---|---|---|
| `nix build .#wasm-acl2` (`make all` in the store, `-j 10`) | ok | 14 s | not run |
| flake check `translate-gen-wasm1` | ok | 11 s | not run |
| `make all` | ok | 11 s | 20 s |
| `make -C translate check` | ok | 69 s | 75 s |
| `make -C translate check-3.0` | ok | 323 s | 325 s |
| `make -C engine check` | ok | 1291 s | 1257 s |
| spec-test-3 results for the demo's 12 scripts | ok | 637 s | 606 s |
| `make -C demo check` | ok | 68 s | 69 s |

Every result line of `data/T0-master/results-master.txt` appears unchanged in
`data/T0-switch/results.txt` (apart from millisecond timings; the modes line
is printed `:MODES-MATCH-MANIFEST` in the `.cert.out`), which keeps more of the
demo's PASS lines. `make all` at 11 s against 20 s is one run each; the
difference was not investigated.

### 3. Certificates made by 8.7 must be removed

cert.pl does not consider a certificate made by another ACL2 out of date. In
the main tree, `make all` under the new default fails at once (`ACL2 Error in
( DEFUN I32-SIGNED ...)` while including `execution`, a book certified by
8.7). Remove the old certificates and their side files, then certify again:

```
find . -path ./.git -prune -o \( -name '*.cert' -o -name '*.cert.out' -o -name '*.cert.time' \
  -o -name '*.port' -o -name '*.fasl' -o -name 'Makefile-tmp' \) -print -delete
```

None of these files is tracked. Do not use the top-level `make clean` for
this: it also deletes every `*.out`, which includes 54 tracked files (the
engine plan's data) and the untracked `translate/tests/spec/results-3.0/`.

### 4. Where the engine gate's 21 minutes go

The engine's 36 books certify in 1291 s of wall time against a sum of book
times of about 1490 s: almost nothing runs in parallel, so more jobs would not
help. The critical path (`data/T0-switch/engine-books.txt`):

| Book | Time | Waits for |
|---|---|---|
| `fast/frame` | 282 s | `machine/machine` |
| `fast/memory` | 388 s | `fast/frame` |
| `fast/fast` | 3 s | `fast/memory` |
| `fast/refine` | 140 s | `fast/fast` |
| `fast/refine-mem` | 40 s | `fast/refine` |
| `fast/refine-step` | 396 s | `fast/refine-mem` |
| the rest of the chain (`refine-op` to `run`) | 36 s | |

Five theorems take 811 s of it (`data/T0-switch/engine-slow-theorems.txt`):

| Theorem | Book | Time |
|---|---|---|
| `FAST-TRY-OP-CALL_REF-ALL-U` | `fast/refine-step` | 204 s |
| `STORE-NUM-VAL-IS-SPLICE` | `fast/memory` | 201 s |
| `STEP/R-THROW-IGNORES-BYTES` | `fast/frame` | 198 s |
| `STORE-PACK-VAL-IS-SPLICE` | `fast/memory` | 154 s |
| `STEP/R-THROW-KEEPS-FAST-STORE` | `fast/refine` | 54 s |

Off the path, `rules/terminal` takes 134 s, 108 s of it
`STEP_READ/SPLIT/SEARCH118-OF-VALS`.

Ways to make it faster, not tried:

- **Dependencies only.** `fast/memory` includes `fast/frame` but uses only
  its definitions (`store-fields-p`, `put-z-bytes`, `put-result-bytes`), not
  its generated lemmas. With the definitions in a book of their own, the two
  would certify in parallel, which would take `fast/frame`'s 282 s off the
  path. Each slow theorem in a book of its own would also run in parallel
  with its neighbours. This changes the engine's book structure, not its
  theorems. Caution: `refine-step` records that the order of its lemmas
  matters (one proof did not come back in 6 hours when it came after the (U)
  lemmas).
- **The proofs.** Profile each of the five theorems
  (`accumulated-persistence`) and narrow its theory or hints.

The cost recurs whenever `translate/gen/wasm-3.0` changes, since every
engine book depends on it: T3 changes the 3.0 output, so each T3 step that
does will pay these 21 minutes.

## Open questions

- Whether to restructure the engine's books for parallelism, or speed up the
  five theorems (4). The engine is the engine plan's code, outside this plan's
  items. A user decision.
- From T0-master, still open: why small books certify about 1.6 s slower under
  master, and the SBCL crash on `call_indirect`.

## Data

`data/T0-switch/`:

- `gates.txt`: exit status and wall time of every gate, and the dev shell's
  `ACL2`.
- `results.txt`: the result lines of `check-3.0`, the engine and the demo.
- `engine-books.txt`: start and end of every engine book (cert.pl's
  `Making`/`Built` lines).
- `engine-slow-theorems.txt`: every `defthm` over 10 s in the engine's big
  books (from their `.cert.out`).

The gates ran with `data/T0-master/run-gates.sh` in a worktree at `e121581`
with this commit's `flake.nix` and the local `translate/tests/spec/{data,
data-3.0}` copied in, inside `nix develop` from that worktree, after `nix
build .#wasm-acl2` and the `translate-gen-wasm1` check.
