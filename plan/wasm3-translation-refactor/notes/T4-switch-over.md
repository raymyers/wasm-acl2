# Switch-over: the evidence for the decision

- Feeds plan item: T4, "Decide whether the new output replaces
  `translate/gen/wasm-3.0` or lives alongside it" (**User decision**)
- Date: 2026-12-09
- Repo commit: `7c2d453` plus the commit that adds this note
- Status: final; the user chose option 1, alongside, on 2026-12-09

## Summary

Who depends on today's output (package `W3T`), and what each way of
switching would cost. Nothing is changed by this note.

- **The idiom generator needs today's output.** `make gen STYLE=idiom`
  loads `gen/wasm-3.0/wasm3` and runs its recognizers to find witnesses
  for the FTY types (`:witness-pkg "W3T"`). Removing today's output needs
  another source of witnesses first.
- **The engine** (`engine/`, package `WE`): 38 books, 9,094 lines, 702
  theorems, 553 uses of `w3t::` in 41 files. Its theorem is stated about
  `w3t::step` and `w3t::steps/%fuel`. Its proofs name rule functions
  (`w3t::step/r-pure`, `w3t::step_read/split`, `w3t::step/search21`, …).
- **By name the gap is small.** Of the 140 `W3T` symbols that the engine
  and the demo name, 107 are functions in both outputs, 10 only in
  today's (helpers that L3 shared or that are numbered differently), 23
  are not functions (`data/T4-switch-over/names-in-both.txt`).
- **By body the gap is not known.** The idiom functions have other
  bodies (`case-match`, FTY recognizers, guards; `STEP/SEARCH21` has five
  more conjuncts since L4). A proof of the engine that opens a rule
  function has to be redone against the new body. Not measured: how many
  of the 702 theorems do.
- **The demo** uses `W3T` in 5 files (`demo/driver/glue.lisp` and
  others), through about 17 names, all driver entry points.
- **The tests**: `translate/tests/sem-3.0` (8 files) and
  `translate/tests/spec` (4) are written for `W3T`; the idiom runs are
  made from them by `sed` (`run.sh`, the Makefile's `spec` target).
- **No theorem links the two outputs.** By the decision of 2026-12-08 the
  official suite stands for per-rule equivalence theorems: 255 of 258
  scripts identical command by command, the other three better only.
  Both books load in one ACL2 session (the name check above does it), so
  a theorem `(equal (w3s::step c) (w3t::step c))` can be stated; it is
  not proved.

## The options

1. **Alongside.** Both outputs stay. Today's is the engine's
   specification and the generator's witness source; the idiom output is
   the readable one. Cost: the idiom output joins the gates (`make gen`,
   certification, the 3.0 tests; about 15 minutes more per `check-3.0`).
   What it does not give: the engine's theorem is about the output nobody
   reads.
2. **Alongside, with a bridge theorem** `w3s::step = w3t::step` (and
   `steps/%fuel`), so that the engine's theorem holds of the readable
   `Step` by one corollary. Cost: a proof over the `Step` clique and the
   functions under it, function by function. T3-shapes' prover check of
   one pass proved 732 of 784 bodies and left 52 for time, so a tail of
   hard functions is to be expected. This goes back, for `Step`, on the
   decision that the suite replaces equivalence theorems.
3. **Replace.** The engine, the demo and the tests move to `W3S`, today's
   output goes. Cost: the engine's proofs against new bodies (size
   unknown, see above), the 10 helper names, a new witness source for the
   generator, the demo's glue, the tests' sources. The largest and the
   least predictable.

## Decision and what was done

**Alongside** (user, 2026-12-09). Done for it:

- `make -C translate check-3.0-idiom`, run at the end of `check-3.0`:
  regenerates and certifies the idiom output, then
  `tests/sem-3.0/check-idiom.sh` requires of the builtins, subtyping and
  instruction-typing tests the line today's output prints, and of every
  function the defun-mode recorded in `tests/sem-3.0/modes-3.0-idiom.lsp`
  (1,761 functions: 743 `:guards`, 916 `:logic`, 102 program). First run:
  10 min 27 s. With one mode changed in the file by hand the script
  reports the difference.
- `README.md`: a paragraph on the second output and what links it to the
  first.
- `step.md`: the gate, and how to update the modes file.

## Evidence


- `data/T4-switch-over/names-in-both.lsp` (run from `translate/`, both
  outputs certified), `names-in-both.txt`.
- Counts by `git grep` at `7c2d453`: `w3t::` in `engine/`, `demo/`,
  `translate/tests/`.
