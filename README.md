# WASM ACL2 Formalization

WebAssembly (Wasm) is a compilation target supported by popular languages including C, C++, Go and Rust. Its official formal semantics is written in the SpecTec DSL.

This repository is an agentic port of the Wasm 3.0 semantics from SpecTec into ACL2. The agents were Claude Code and OpenHands, using the Claude Opus 5.5 and Fable 5.2 models. It passes 99.99% of the commands of Wasm's official test suite.

**LLM-use disclosure**: This is agent-generated code. It has not yet been evaluated by qualified researchers. We invite feedback on improvements, so that this experimental port can be refined into a reusable foundation and contributed to the ACL2 community books.

The repository holds the WebAssembly 3.0 semantics generated from SpecTec, under `translate/` (next section), and a verified engine and a browser demo built on it (sections below). Earlier phases of the work are in the `old-phases` branch: the WASM 1.0 and 2.0 translation targets, the first, more verbose style of the 3.0 output, and an agent-written WASM 1.0 formalization.

## Generated from SpecTec: WASM 3.0

`translate/il2acl2/` is a translator, written in ACL2, from SpecTec's elaborated IL to ACL2 definitions. The output, `translate/gen/wasm-3.0` (package `W3T`), is not checked in and never edited by hand: it is a deterministic function of the checked-in IL, the configs in `translate/config/` and the translator. No theorem connects the output to the SpecTec source: the translator is trusted, and the evidence for correctness is testing. [trust.md](trust.md) lists everything that must be trusted.

- **What is translated.** Syntax, validation, numerics, execution and the binary format (25 of 37 spec files; the text format and the soundness judgements are not).
- **What it looks like.** Rules are `case-match` patterns, the syntax is FTY types, guards come from the signatures. 26 books, about 38,000 lines, 1,761 functions: 743 with guards verified, 916 in logic mode, 102 in program mode. It certifies with no stubs and no dropped rules; execution (`STEP`, `STEPS`) is in logic mode.
- **Evidence.** The official spec-test-3 suite, run through the generated parser, validator, instantiation and step function: 64,013 of 64,018 commands pass with an hour per script (last recorded run; the 5 others are exhaustion assertions the driver skips). 8,724 scalar and 1,008 SIMD vectors, and 24 instruction-typing cases, agree with V8.

```bash
nix develop
make -C translate check        # regenerate, check determinism, certify (about 4 min), run the test books
make -C translate spec-data spec   # the spec-test-3 suite (about an hour)
make -C engine check            # certify the engine books
make -C demo check              # build the browser demo and run its tests
```

Two records keep certification short and reproducible. `config/wasm-3.0-admit.lsp` says in which form each function certifies (guards verified, logic, program), so that the output states it directly instead of trying alternatives; `make -C translate admit` rewrites it. `config/wasm-3.0-witness.lsp` holds an example value for each FTY type that needs one; it is kept by hand, and ACL2 checks each value when the output is certified.

Plan and notes, with the measurements behind the numbers: [wasm3-translation-refactor](plan/wasm3-translation-refactor/plan.md).

## Verified engine for WASM 3.0 (work in progress)

`engine/` is a second, faster definition of WASM 3.0 execution in ACL2, with the generated `translate/gen/wasm-3.0` as its specification. It is proved, for a configuration run by the function the drivers call, that the engine follows that specification or stops, and that a result of the engine is the specification's result. Host calls are outside: the engine stops at one. [engine/THEOREM.md](engine/THEOREM.md) is a guide for inspecting the theorems; [evidence.md](plan/wasm-engine/evidence.md) states what is proved, what is only tested, and what is neither. `make -C engine check` certifies every engine book and fails if one contains `skip-proofs` or `defaxiom`. It needs `make -C translate check` first. Plans: [plan.md](plan/wasm-engine/plan.md), [plan2.md](plan/wasm-engine/plan2.md).

The engine's target workload is the workshop talk's slides: `make -C engine slides` renders them with a bitmap renderer and compares each slide with V8, inside the theorem, and [engine/tex/](engine/tex/README.md) runs TeX (`tex.wasm`) to typeset the deck (not part of `check`; outside the theorem, since TeX calls host functions). The LaTeX source of the talk is `latex-slides/`.

## Browser demo

`demo/` runs WASM 3.0 modules in the browser with the generated semantics, compiled to JavaScript through JSCL, and shows each reduction step with the spec rules behind it. The JavaScript runs the executable definitions without checking guards; the evidence that this gives ACL2's results is testing (`make -C demo check`). Build and checks: [demo/README.md](demo/README.md).
