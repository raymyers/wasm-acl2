# What must be trusted

This file lists what one has to trust to believe that the generated ACL2
semantics (`translate/gen/wasm-3.0`, package `W3T`) is the WebAssembly 3.0
semantics, and what the engine and the demo add to that list.

No theorem connects the generated semantics to the SpecTec source. The
translator is not verified. The case for correctness is the list below plus
testing.

## 1. Trusted to be right

Nothing checks these except the tests of section 4.

| What | Where | Note |
|---|---|---|
| The SpecTec source, as the definition of WASM 3.0 | pinned revision, `translate/il/SPECTEC_REV` | 25 of its 37 files are translated: syntax, validation, numerics, execution, binary format. The text format and the soundness judgements are not. |
| SpecTec's front end, which elaborates the source to the IL | flake package `spectec`; the IL is checked in under `translate/il/` | Built with one patch of ours, `nix/spectec-ast-print-hints.patch`. `make -C translate check-il` shows the checked-in IL is what the pinned SpecTec produces. |
| The translator | `translate/il2acl2/`, about 9,300 lines of ACL2 in program mode | The largest unverified piece. |
| The translation config | `translate/config/wasm-3.0.lsp`, 22 entries, each with its reason; `wasm-3.0-idiom.lsp`, 2 entries | Where the output is not a literal reading of the IL. See section 2. |
| The hand-written runtime | `translate/rt/`, about 900 lines | The primitives the spec leaves as builtins (integer and float operations, byte encodings, UTF-8), and support functions the output calls. |

## 2. Where the output departs from a literal reading of the IL

The config file is the authoritative list; every entry states its reason
there. Each claim below that an entry does not change the meaning is an
argument in that reason, not a theorem.

**Hand-written in place of generated code**

- `utf8` and `utf8single`: the spec defines them by equations in the
  inverse direction.
- `Instrs_ok` (typing of instruction sequences): a hand-written sequencer
  replaces the five structural rules. Every type it proposes is checked by
  the generated `Instr_ok`, so its reason argues that a mistake can make it
  reject a valid sequence, not accept an invalid one.
- `Module_ok`: a hand-written entry proposes the two contexts; the
  generated rule then checks every premise with them as inputs.

**Corrections to the IL**

- `Belem`: the IL groups all `ref.func` of an element segment into one
  expression; the patch makes one expression per element.
- Section lengths (`||BX||`): the IL elaborates `len = ||BX||` to
  `len = 0`; the item is parsed from exactly `len` bytes instead.
- Three patches to `Instr_ok` (block, loop, try_table, if) pass an empty
  list of initialized locals where the IL leaves it unbound.

**Fixed choices and bounds**

- Nondeterminism is fixed: `$ND` and the relaxed-SIMD parameters take one
  deterministic profile.
- Execution (`STEPS`) stops after 1,000,000 steps (`%FUEL`).
- Type validation and subtyping (the `Heaptype_ok` group, 19 relations)
  stop at depth 10,000 (`%TFUEL`).
- Host calls go through a hook (`%HOSTCALL-HOOK`); what a host function
  does is outside the semantics.

**Search strategies**

- `Step/ctxt-instrs` uses a directed split search in place of the generic
  one. Its completeness against the generic search is recorded in the
  config as an open obligation.
- Single-witness premises (`Ref_ok`, `Externaddr_ok`): a premise that takes
  a value from a relation and then constrains it tries one witness. The
  config marks this entry provisional.
- Splits that start at a fixed tag, and bindings moved behind tests
  (`growmem`, `growtable`): argued to give the same results.

**Termination, mode and speed**

Measures and lemmas for termination, memoization of the typing search,
`make-list` for constant iterations, time-limited admission attempts, the
split of `instr` into families, and the derived check for `Step_read`.
These are argued to leave the meaning unchanged.

## 3. Trusted as tools

- **ACL2, its community books and SBCL.** Certification shows that every
  definition is admitted, with no `skip-proofs` and no `defaxiom`, and that
  guards hold for the functions whose guards are verified. It says nothing
  about agreement with the spec.
- **Nix and the pinned inputs** (`flake.lock`), for reproducing the build.

Two records cannot change the meaning. `config/wasm-3.0-admit.lsp` only
says in which mode each function certifies. `config/wasm-3.0-witness.lsp`
is checked by ACL2 at certification. The determinism check
(`make -C translate check-gen`) shows that the output is a function of the
checked-in inputs alone.

## 4. The evidence, and what it trusts

- The official spec-test-3 suite, run through the generated parser,
  validator, instantiation and step function: see the README for the
  figures of the last recorded run. The exhaustion assertions are skipped
  (the spec has no call-stack limit).
- Numeric and SIMD vectors and instruction-typing cases, compared with V8
  (`make -C translate check`).

The evidence itself trusts:

- the test driver, `translate/tests/spec/t7-lib-3.0.lisp`;
- the conversion of the suite's scripts to data
  (`translate/tests/oracle/gen-spec-tests.mjs`, with the reference
  interpreter);
- V8 as the oracle for the vectors and typing cases.

Tests cover what they exercise. Rules that the suite reaches rarely, and
the rejection of invalid modules, have less evidence than ordinary
execution.

## 5. What the engine adds

Nothing beyond ACL2 and SBCL for what its theorems cover. They say that the
engine computes what the generated semantics computes, under their stated
hypotheses, so the engine is as right as that semantics. What is proved,
what is only tested and what is neither:
[engine/THEOREM.md](engine/THEOREM.md) and
[plan/wasm-engine/evidence.md](plan/wasm-engine/evidence.md). Host
functions and the TeX driver's loader are trusted
([engine/tex/README.md](engine/tex/README.md)).

## 6. What the demo adds

All of these are covered by tests only (`make -C demo check`):

- JSCL, the Lisp-to-JavaScript compiler;
- the extractor (`demo/extract/`), including its rewrites of recursion
  into loops;
- the JavaScript shim (`demo/shim/`): numbers, list functions, `%SIZE`;
- unchecked guards: the JavaScript runs the executable form of every
  definition, where ACL2 would use the logical one when a guard fails
  ([demo/README.md](demo/README.md), "Guards").
