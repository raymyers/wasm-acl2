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
