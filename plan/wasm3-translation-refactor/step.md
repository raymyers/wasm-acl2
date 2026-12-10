PLAN is plan/wasm3-translation-refactor/plan.md
Notes are in plan/wasm3-translation-refactor/notes/ (conventions and index: notes/README.md)

Assume no memory of earlier sessions. Everything needed is in PLAN and the notes.

Execute these steps:

* Read PLAN "Current state", then the notes index, then the notes for the item you will work on.
* Choose the next unchecked item, in order T0 to T4.
  * Stop for the user at any item or decision marked **User decision**, and at the open decisions in PLAN. Do not choose a default. Record the question and the evidence for it in a note and in "Current state".
  * An item that says to stop and report (T1's scaling check) is a bail if its condition holds.
* Check `git status` and `git log`. You decide whether to finish or discard uncommitted changes.
* Complete and verify the item. The gate depends on what changed. It must stay green and must not be weakened:
  * Always: `make -C translate check` (the only gate since the consolidation of 2026-12-09: regenerates `gen/wasm-3.0`, checks determinism, certifies, runs the test books and the mode manifest).
  * When the output changes: also `make -C engine check`, once the engine is migrated. The engine's theorems name the generated functions.
  * A change of defun-modes fails `t0-modes-3.0`. If it is intended, run `make -C translate modes`, commit the new `tests/sem-3.0/modes-3.0.lsp`, and list the changed functions in the note.
  * When a function's admission changes (a new function, a guard that now verifies or no longer does), certification fails at that function: run `make -C translate admit` and commit `config/wasm-3.0-admit.lsp`.
  * The official suite is not in the gate: after a change of the output, run `make -C translate spec` (an hour) and compare `tests/spec/results-3.0/SUMMARY` with the run before.
* If successful, in one commit with the work:
  * mark the item complete in PLAN, with measured results and a link to the note
  * add or update the note's row in the notes index
  * update PLAN "Current state" (next action, anything in progress, decisions)
* Otherwise stop, but first record what was tried and why it failed in a note, and update "Current state".
* Commit on the current branch, never on `main`. On `main`, first create `translation-refactor` from HEAD.

# Tech guidelines

Use Nix to run the toolchain: `nix develop` sets `ACL2` and `CERT`, and the gates use them. Since T0 the default `acl2` is ACL2 master, pinned in `flake.nix`, with FTY certified.
For interactive ACL2 work use the `acl2-mcp` tools (`start_session`, `evaluate`, `end_session`), and end your sessions when done. They run the same ACL2.
The main tree's `translate/tests/spec/results-3.0/` (untracked) can be stale: if `make -C demo check` reports DISAGREEMENT at `conformance-quick`, regenerate the results first (`make -C translate spec`).

Generated code is changed only through the translator. Never edit `translate/gen/` by hand.
Style of emitted and hand-written code (every point below was tried in the prototype, `translate/idiom/sample.lisp` in the `old-phases` branch):
* No new macros. Use ACL2 built-ins and standard libraries: `case-match` for rule heads, `b*` for premises, `cond` for function clauses, `case` on a byte, FTY's `-case`, accessors and `b*` binders.
* `case-match` takes a variable: bind a computed subject with `b*` first. A variable that occurs twice in a pattern must match equal values; `!x` matches a variable bound earlier.
* FTY types use `:layout :list`. They then build exactly the generated data, `(:CONST (:I32) 5)`, and their recognizers check what the generated ones check.
* Keep the generated data and conventions: keyword-tagged lists; a rule returns `(list result)` or `nil`; a grammar returns `(list value rest)` or `nil`.

Equality theorems (new function = literal translation):
* Work in a package where `len` is ACL2's `len` (the prototype used `W3I`).
* Use the rule `equal-len-constant` (`(len x) = n` as `consp`s), and disable the type predicates (`val-p`, `instr-p`, …): with `instr-p` enabled, one proof took 139 s; with it disabled, 0.13 s.
* For a type predicate the proof needs a field of, state one inversion lemma per constructor ("an `instr-p` tagged `:const` has a `num_-p` payload"), proved with the predicate enabled, then disable the predicate.
* Program-mode functions can't be proved: test them against the generated function, and say in the note which items are tested rather than proved.
* A rewrite like a sequence split computed instead of searched needs a general lemma. Prove it once for the parameterized search and instantiate it per rule (functional instantiation). Don't write per-rule lemma sets.

Before generating something for the whole of 3.0, measure it at small sizes: 1/4, 1/2 and all. `definductive` went from 53 s at 8 rules to over 13 minutes at 16 (`translate/idiom/NOTES.md` in `old-phases`, "Not pursued").
A theorem's hypotheses are part of the result. When one is added to make a proof go through, record it and its reason in the note and in PLAN "Current state".
Numbers in PLAN come from a measurement, never from an estimate.
Do not leave findings only in the conversation, a scratch directory or /tmp.
In project prose, say LLM or name the model; don't write "AI".
