# FTY types for the whole syntax, emitted by il2acl2

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`", stage S2
  (FTY types for the whole syntax in one package)
- Date: 2026-12-08
- Repo commit: `61ccffb` plus the commit that adds this note
- Status: final

## Summary

`make gen SPEC=3.0 STYLE=idiom` now also writes FTY types for every syntax
definition of the 3.0 IL into the idiom output: `gen/wasm-3.0-idiom/syntax.lisp`
in package `W3SF`, after the idiom book (`wasm3`). The prototype's generator
(`translate/idiom/fty/gen`) moved into the translator as `il2acl2/fty.lisp`
and covers the whole syntax in one output: each type once, in IL order.

- 191 types: 75 sums, 5 products, 17 records, 3 aliases, 60 leaves, and 31
  parameterized types, which have no FTY type.
- The book certifies in 110.0 s.
- Each FTY recognizer agrees with today's generated one (`W3T`) on 6,873
  sample values over all 160 types that have one. There are no
  disagreements and no evaluation errors.
- No equality theorems (user decision 2026-12-08). The rules of the idiom
  output still call the generated recognizers (S3 changes that).
- Gates: `make check` and `make check-3.0` pass, and today's 3.0 output is
  unchanged.

## What is emitted

| IL form | FTY | Count |
|---|---|---:|
| variant with tagged cases | `deftagsum :layout :list` | 75 |
| one atom-free case of several fields | `defprod :layout :list` | 5 |
| record | one-product `defflexsum` | 17 |
| alias of a type with an FTY type of its own | `deffixtype` naming the target's functions | 3 |
| elided newtype; alias of a primitive, of a parameterized instance or of an iteration | leaf: a fixtype around the generated recognizer, plus its basic fact | 60 |
| type with parameters (`num_(nt)`, `list(X)`) | none: fields of these types are untyped and checked by `:require` | 31 |
| `X*` of a type | one `deflist X-LIST` per element type, made where first needed | 55 |
| `X?` | fixtype `X-OPT` (nil or `(v)`) | |
| recursive group | `deftypes` only for a cycle: `ref` and `instr`; the `typeuse` group has none (T1-fty-forms §2) | 2 |

The plan's points for S2:

- **The spec's families for `instr`.** The family table is the entry
  `(:families "instr" :table …)` in the new `config/wasm-3.0-idiom.lsp`.
  It is kept out of `wasm-3.0.lsp`, because today's output header lists
  every entry of that file. The fragments come from the IL build: the flake
  now writes `il/wasm-<v>.fragments.lsp` (2.0, 3.0) with
  `il2acl2/spec-fragments.sh`, moved from the prototype. `make il` installs
  the file and `make check-il` compares it; it is identical to the
  prototype's `fragments-3.0.lsp`. The checked-in IL itself is unchanged.
- **`LIST` and the `b*` names available.** `W3SF` imports ACL2's exports, the
  Common Lisp symbols (`WHEN`, `UNLESS`, `LIST`, …, as the STD package does),
  `B*`, `DEFINE`, `DEFRET` and a few more standard names. It leaves out only
  the names the types define or derive, 12 of them in all: `GLOBAL-TABLE`,
  `GLOBAL-TABLE-CARS`, `GLOBAL-TABLE-CARS1`, `GLOBAL-VAL`, `LABELS`,
  `MAKE-METHOD`, `MAKE-MV-NTHS`, `NAME-CHAR`, `RETURN`, `START-PROOF-TREE`,
  `STORE-VALUE` and `TYPE`. To keep it that small:
  - A type whose name is an imported symbol gets `^R`, the translator's
    suffix for reserved names. There are 15: `bit byte catch char code deftype
    exp export import local null state table type zero` (so `STATE^R-P`,
    `NULL^R-P`). `code` is among them because its derived names would hide
    `CODE-CHAR`.
  - A field named after a kept name (`LIST`, `NULL`, …) gets `^R`. A field
    named after another Common Lisp symbol (`TYPE`, `RETURN`, `LABELS`)
    becomes the package's own symbol, so those three are not imported.
  - Phase 1 fails if a kept name (`LIST B* WHEN UNLESS IF MV NULL STATE CAR
    …`) would be lost.
- **Field names from the spec's variables.** The flake also writes
  `il/wasm-<v>.vars.lsp` (`il2acl2/spec-vars.sh`: `var l : labelidx` →
  `("l" "labelidx" file)`). A field whose IL name spells its type is named
  by the type's first variable. A type without a variable takes that of the
  type it is an alias of. `list(X)` counts as `X*`. Examples:
  - `BR_TABLE l* l` → fields `L-STAR`, `L`;
  - `BLOCK bt in*`;
  - `IF bt in* in*-2` (`IN-STAR-2`);
  - `CALL x` (funcidx → idx → `x`);
  - `SELECT t*?` → `T-STAR-OPT`;
  - `BR_ON_CAST l rt rt-2`.

  A variable that mangles to a reserved name (`t` alone, for `valtype`)
  gives way to the type's name. Record fields keep their atoms (`LOCALS`,
  `MODULE`).
- **A family-free kind test.** `INSTR-FLAT-KIND` is the case's tag whatever
  its family: `(case (instr-kind x) (:num (instr-num-kind
  (instr-num-wrap->val x))) …)`. Its guard, `(instr-p x)`, is verified.
- **Basic facts for leaf types.** 57 of the 60 leaves get a
  `:compound-recognizer` rule taken from their definition: 46 `natp`, 2
  `integerp`, 4 `consp`, 5 `true-listp` (`NATP-WHEN-U32-P`,
  `TRUE-LISTP-WHEN-NAME-P`). All prove by enabling the wrapper.
- **One list type per element type.** 55 `deflist`s.

## How it runs

- `make gen SPEC=3.0 STYLE=idiom` runs the main translator as before, then
  `make fty`.
- `make fty` certifies today's output `gen/wasm-3.0/` if needed, then runs
  `il2acl2/run-fty.lsp`. That run includes today's output, because its
  `W3T` recognizers decide the witnesses: values for every case with a
  `:require` and for every leaf. The `W3T` recognizers have the same
  definitions as `W3S` (T3 S1). They are run at generation time, so the
  idiom output need not be certified first, which S3 will need (its rules
  will come after the types).
- Witnesses could instead be a checked-in data file made once by a tool.
  This was not done: running today's recognizers needs no extra file.
- Phase 1 writes `package-fty.lsp`; phase 2 writes `syntax.lisp`. With the
  idiom style the output's `portcullis.acl2` loads `package-fty.lsp` too.
  Today's output is unchanged.
- `FTY_LIMIT=n` writes `syntax-n.lisp`, the first n types in IL order, in
  the package of the whole. It is for measuring at smaller sizes.
- The idiom output is not in a gate. Certify it with `cert.pl
  gen/wasm-3.0-idiom/syntax`, which certifies `wasm3` first.

## Measured

Certification of the FTY book (`data/T3-fty-types/times.txt`; cert.pl, one
book at a time):

| Types (IL order) | Events | Book |
|---:|---:|---:|
| 48 (1/4) | 255 | 8.9 s |
| 96 (1/2) | 339 | 17.8 s |
| 120 | 366 | 19.0 s |
| 141 (adds `ref`, `val`, `frame`, `instr`) | 539 | 74.6 s |
| 191 (all) | 668 | 110.0 s |

Up to 120 types the time is about linear in the number of events. The
four types from 121 to 141 add 55.6 s, nearly all of it `instr`: its
`deftypes` takes 16.1 s and its family `deftagsum`s 8.6, 5.7 and 4.5 s. The
prototype measured `instr` split alone at 38 s (T1-fty-scaling §6). The
last 50 types add 35.4 s, most of it records (`context`, `moduleinst`,
`store`, …) and their lists. So the cost tracks the size of the types, not
their number, and no type's cost depends on the others. That is not the
superlinear growth T1 stopped for, which came from one sum's cases.

From scratch (all parts recertified, `-j 4`), the idiom output with this
book took 7 min 11 s. The first full run, before two fixes below, took
121.8 s for the book.

Sample comparison (`data/T3-fty-types/compare.lsp`, results in
`compare-results.txt`):

- Every type with an FTY type is checked, 160 in all; an alias is checked
  through its target.
- The samples are:
  - the IL candidates the generated recognizer accepts (up to 12);
  - each case's unfiltered candidates (up to 30, for sums and products);
  - mutants: the last field dropped, an extra field, an improper end;
  - `nil`, `7`, `(:no-such-tag)` and `(:%rec)`.
- Result: 6,873 values, 3,936 accepted, no disagreement. An evaluation
  error on either side would count as a disagreement.
- `instr` alone: 2,529 values, 1,529 accepted.

## Gates

- `make check` (1.0): passes. The IL is reproducible and the 1.0 output
  regenerates unchanged.
- `make check-3.0`: passes in 5 min 32 s, with the same results as before:
  - numerics 8724/8724, SIMD 1008/1008, 480 relaxed;
  - builtins 26/26, subtyping 46/46, typing 24/24;
  - 0 stubs; the mode manifest unchanged.

  Today's 3.0 output regenerated byte-identical (checksums of every file
  before and after), so the engine check is not needed.

## Findings

1. **FTY reserves `X`.** FTY's default name for the whole value is `X`, and
   it refuses a field of that name. With the spec's variables, `x` (any
   index) is a common field. Every FTY event now gets `:xvar SELF`.
2. **Program-mode crash.** `fty-split` read the products after a fixed
   number of keyword arguments. The new `:xvar` shifted them, and in
   program mode `(cdr 4)` crashed SBCL with a memory fault ("Unhandled
   memory fault at #x1") instead of an ACL2 error. ACL2 then exited with
   status 0, so `make` did not notice. `make fty` now fails on a raw Lisp
   error, as `make gen` already did.
3. **cert.pl doesn't track `package-fty.lsp`.** The portcullis loads it, but
   rewriting it did not make cert.pl recertify the parts. A change to the
   FTY package's imports therefore needs the certificates removed by hand,
   or a regeneration of the parts.
4. **Witness search is fast.** `make fty` takes 6.2 to 7.2 s in all
   (loading today's output included), witnesses for all 191 types
   included. Two runs write byte-identical `syntax.lisp` and
   `package-fty.lsp`.
5. **Proofs.** The leaf facts and FTY's own obligations proved without
   hints. The slowest leaf fact is `TRUE-LISTP-WHEN-EXPR-P`, 4.9 s.

## Not done

- Subtype inclusion theorems (`storagetype-p` from `valtype-p`; T1-fty-forms
  §3).
- Rules using the types: S3 (heads as `case-match` patterns, FTY recognizers
  as guards) and S4 (accessors).
- `make check-gen` for the idiom output. Determinism of the FTY phase was
  checked by hand (two runs, same files), not by a gate.

## Data

`data/T3-fty-types/`:

- `times.txt`: certification times at 48, 96, 120, 141 and 191 types, and
  the slowest events.
- `compare.lsp`: the comparison with `W3T`; `compare-results.txt`: its
  per-type output.

To reproduce, from `translate/` in `nix develop ..`:

1. `make gen SPEC=3.0` (today's output), then `make gen SPEC=3.0
   STYLE=idiom`;
2. `$CERT gen/wasm-3.0-idiom/syntax`;
3. `make fty SPEC=3.0 STYLE=idiom FTY_LIMIT=48` and certify
   `syntax-48`, for each size;
4. `acl2 < ../plan/wasm3-translation-refactor/notes/data/T3-fty-types/compare.lsp`.
