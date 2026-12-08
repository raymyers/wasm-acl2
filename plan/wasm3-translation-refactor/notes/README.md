# Translation refactor notes

Findings from the items of [../plan.md](../plan.md). Conventions (layout,
note header, session protocol) are those of
[the prep notes](../../wasm3-translation-prep/notes/README.md), with two
changes: notes are named by item, `T<k>-<slug>.md`, and the header field is
"Feeds plan item" in place of "Feeds wasm3 plan".

**Rule**: if a finding is not in a note here (or in `../plan.md`), it does
not exist.

## Index

| Note | Item | Status | One line |
|---|---|---|---|
| [translate/idiom/NOTES.md](../../../translate/idiom/NOTES.md) | before T0 | final | Ten generated rules written idiomatically (`case-match`, `b*`; `sample.lisp`): eight proved equal to the generated function, two program-mode ones tested; what makes the output long and what replaces it; two faithfulness observations (`br-label-zero` doesn't check `n`, `$default_` accepts a malformed option); `definductive` tried and dropped (53 s at 8 rules, over 13 min at 16) |
| [T0-master.md](T0-master.md) | T0 (whole repository under `acl2-next`) | final | All gates pass under ACL2 master with results identical to 8.7, after `acl2-next` certifies every system book and the demo shim defines `ACL2::COERCE` (split from CL's in ACL2 8.8); wall times (`make all` 9 / 20 s, `check-3.0` 304 / 325 s, engine 1195 / 1257 s); stale local `results-3.0`; SBCL crash on `call_indirect` under master |
| [T0-switch.md](T0-switch.md) | T0 (master the default `acl2`) | final | `packages.acl2` is master `fa78e6b`, `acl2-next` dropped; every gate passes in the dev shell with the results of the `acl2-next` run (engine 1291 s, `check-3.0` 323 s); certificates made by 8.7 break the build and must be removed (not with `make clean`, which deletes tracked `*.out`); the engine gate's 21 min are one serial chain of books, five theorems 811 s, and `fast/memory` waits for `fast/frame` without needing its lemmas |
| [T1-fty-scaling.md](T1-fty-scaling.md) | T1 (FTY generator prototype; scaling on `instr`) | final | Prototype generator `translate/idiom/fty/gen` writes `instr`'s `deftypes` (`:layout :list`) with `:require`s compiled by the translator and per-case witnesses; FTY needs guard-verified recognizers (`ec-call` wrappers); `instr` has 116 cases and its `deftypes` takes 2.7 / 11.6 / 26.6 / 64.6 s at 29 / 58 / 87 / 116, about n^2.3: stopped for a user decision. Option 2 measured: `instr` in the spec's 8 families (a `defflexsum` join; `deftranssum` refuses recursive members) certifies in 38 s and includes in 0.46 s (one sum 68 s, 1.6 s), same data and names, two-level case for non-recursive cases. Decided: option 2; families from the spec's fragments by procedure (`gen/spec-fragments.sh`) plus an 8-line merge table |
| [T1-fty-forms.md](T1-fty-forms.md) | T1 (map each IL type form to FTY) | final | Tagged variants → `deftagsum :layout :list`; atom-free multi-field case → `defprod :layout :list`; records → one-product `defflexsum` (`:layout :alist` keys don't match); aliases of FTY types → `deffixtype`; subtypes (inlined cases) → inclusion theorems; parameterized types and elided newtypes have no FTY form (`:require`, leaf fixtypes); `list(X)` is unchecked against X, so the `typeuse` group has no FTY cycle: the generator orders types and uses `deftypes` only for cycles. Shown on the `typeuse` group, `moduleinst`/`frame`, `ref` |
| [T1-fty-equality.md](T1-fty-equality.md) | T1 (each FTY recognizer `equal` to the generated one) | final | Generated `<book>-equal.lisp` per FTY book, all eight certified (3–7 s small groups, 55 s full `instr`, 22–26 s splits). Six proof patterns in `idiom/fty/support/equal-support.lisp`: induct on FTY's clique (the generated one has 472 cases); open large recognizers once by `:expand`, never enable them or `INSTR-FAMILY` (10–40 min dead ends, measured); FTY's last flexsum kind is a default. Guidance for proofs about `instr`; nine duplicate `instr*` helpers on the generated side |
