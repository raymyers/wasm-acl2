# FTY for each IL type form

- Feeds plan item: T1, "Map each IL type form to FTY, or record that it
  doesn't fit" (variants, records, subtypes, parameterized types, lists and
  options, mutual recursion)
- Date: 2026-12-08
- Repo commit: `d2399a3` plus the commit that adds this note
- Status: final

## Summary

Every IL type form has an FTY mapping, or a recorded reason it has none. The
mapping is shown by the prototype generator (`translate/idiom/fty/gen`) on
three more groups besides `instr`, all certified under ACL2 master:

- the IL's other recursive group, `typeuse` … `rectype` (8 types);
- the records `moduleinst` and `frame`;
- the self-recursive `ref`.

Each new FTY recognizer agrees with the generated one on sample values built
from the IL. Parameterized types (31 of 191) have no FTY form: a field of
such a type stays untyped, and a `:require` calls the generated recognizer.

## The mapping

Counts are from the IL survey (`T1-fty-scaling/il-type-forms.txt`; 191
types).

| IL form | Count | FTY | Shown on |
|---|---:|---|---|
| variant with tagged cases, `(:TAG f …)` | 127 variants | `deftagsum :layout :list` | `instr`, `typeuse` group, `ref` |
| variant with one atom-free case of k ≥ 2 fields: a bare list `(f1 f2)` | (19 atom-free in all) | `defprod :layout :list`, no tag | `fieldtype` |
| one atom-free case of 1 field (elided newtype: `uN`, `byte`, `name`) | | none: the value is the payload; a fixtype around the generated recognizer | the leaves |
| record, `(:%REC (:F1 . v1) …)` in field order | 17 | one-product `defflexsum`, explicit accessors | `frame`, `moduleinst` |
| alias of an FTY type (`tagtype` → `typeuse`) | 4 (24 more chain through aliases) | `deffixtype` naming the target's functions | `forms-probe.lisp` |
| alias of a parameterized instance (`u32` = `uN(32)`), of a primitive, of an iteration or a tuple (counts of one-instance aliases) | 17, 6, 6 | fixtype around the generated recognizer | the leaves |
| parameterized type (`num_(nt)`, `list(X)`); 12 have one instance per argument | 31 | none: FTY types take no parameters; fields untyped, `:require` calls the generated recognizer | 22 fields of `instr`, `comptype`, `rectype` |
| subtype (the IL inlines the cases: `storagetype` ⊇ `valtype`, `heaptype` ⊇ `absheaptype`, `val` = `num` ∪ `vec` ∪ `ref`) | | one sum per type over the same data, plus inclusion theorems | `forms-probe.lisp` |
| list `X*` of a named type | 83 lists | `deflist :true-listp t` | `instr-list`, `typeuse-list` |
| option `X?`, encoded `nil` or `(v)` | 23 | fixtype (FTY's `defoption` is `nil` or `v`) | `null-opt`, `mut-opt` |
| list of options, option of a list | 1, 1 | untyped field and `:require`, or fixtype | `frame`'s `LOCALS` |
| case premises | 55 cases | `:require`, `:reqfix` to a witness found by the generated recognizer | `instr` (3 cases) |
| mutual recursion | 3 groups | `deftypes` when the FTY references form a cycle; otherwise one event per type, ordered | `instr`, `ref` (cycle); `typeuse` group (none) |
| `nat`, `int`, `text` | | FTY's base fixtypes (`natp`, `integerp`, `stringp`) | — |

## Findings

### 1. Records: `:layout :alist` doesn't fit; a `defflexsum` does

FTY's `defprod :tag :%rec :layout :alist` builds `(:%REC (LOCALS 1 2)
(MODULE . 7))`, keyed by plain symbols. The generated data uses keywords,
`(:%REC (:LOCALS 1 2) (:MODULE . 7))`, in fixed order. A one-product
`defflexsum` gives the exact shape: `:shape` checks the head, length, keys
and order; field `i` is `(cdr (car (cdr^i x)))`; the constructor is `(list
:%rec (cons :locals locals) …)`. The shape must test `(consp x)` before `(car
x)` for FTY's guard proofs. Both records certify (3.8 s); `frame`'s
`LOCALS` (`(val?)*`) is checked by a helper the translator compiles.

### 2. `list(X)` is not checked against X, so a recursive group may not be recursive in FTY

`syntax list(syntax X) = X* -- if |X*| < 2^32`. The translator does not
check type parameters (`il2acl2/compile.lisp:579`), so `LIST-P` checks only
`true-listp` and the length. `rectype` is `REC list(subtype)` and
`comptype`'s `STRUCT` is `list(fieldtype)`: the generated recognizers accept
any list there. An FTY field typed `subtype-list` would be stricter, and the
equality theorem would fail. So these fields are untyped with `:require
(list-p …)`. The group then has no cycle among FTY types: `subtype` →
`comptype` → `fieldtype` → `storagetype` → `heaptype` → `typeuse` →
`rectype`. In `deftypes` FTY rejects it ("couldn't find a base case for
tagsum SUBTYPE"). The generator now orders a group's types by the types
their fields name, and uses `deftypes` only when a cycle remains (a type
naming itself counts, as `ref`'s `REF.EXTERN ref` does). The 8 types
certify in 5.8 s.

This is also a faithfulness observation: the generated `rectype-p` accepts
a `REC` of anything shorter than 2^32. If the translator checked `list(X)`'s
elements, the group would be recursive again and need `deftypes` with a
base case.

### 3. Subtypes are theorems

The IL inlines a subtype's cases into the supertype, so each type is its own
sum over the same data, and constructors repeat per type
(`valtype-i32`, `storagetype-i32`). Inclusion is a theorem:
`storagetype-p-when-valtype-p` and `heaptype-p-when-typeuse-p` prove at once
by enabling the two recognizers (`translate/idiom/fty/typeuse/forms-probe.lisp`).
The generator could emit them where one type's cases are a subset of
another's; not done.

### 4. Aliases

An alias of an FTY type is FTY's own alias: `(fty::deffixtype tagtype :pred
typeuse-p :fix typeuse-fix :equiv typeuse-equiv)`. A product can then type a
field `tagtype` (`forms-probe.lisp`). An alias of anything else (a
parameterized instance, a primitive) is a fixtype around the generated
recognizer, as the leaves are now.

### 5. The generator, changed for this item

- `fty-group-1` dispatches on the deftyp: tagged variant → `deftagsum`; one
  atom-free case with several fields → `defprod :layout :list`; record →
  `defflexsum` (`fty-rec`); anything else is reported
  (`:newtype-or-mixed`, `:form-not-mapped`).
- Witness candidates for an atom-free case with several fields are the bare
  list; before, they kept only the first component.
- `topo-evs`: ordering and the cycle test of finding 2.
- Output files are named after the group (`typeuse-100.lisp`), and
  `leaves.lisp` includes the 3.0 books relative to the output directory.
- `gen/run-typeuse.lsp`, `gen/run-records.lsp` and `gen/run-ref.lsp` write
  `idiom/fty/typeuse/`, `records/` and `ref/`. The `instr` outputs changed
  only in their header comments.

### 6. Same data

Each FTY recognizer agrees with the generated `W3T` one on sample values
from the IL: 12 accepted values per type (6 for `rectype`) and 16 rejected
(a dropped field, an extra field, an improper end, non-values). This is
weaker than the `instr` comparison (2749 values), since the generator caps
candidates at 12 per type. The equality theorems (the next T1 item) are the
proof.

## Not done

- One output for the whole syntax. Each group is written to its own
  directory with its own `W3F` package, because a type is a wrapper in one
  group's leaves and an FTY type in another's group (`valtype` in `instr`'s
  leaves and in the `typeuse` group). The real emitter (T3) writes all
  types once, in dependency order, with leaves only for what has no FTY
  form.
- Generated subtype theorems (finding 3) and aliases (finding 4).

## Data

`data/T1-fty-forms/`:

- `results.txt`: certification times of the new books, and the comparison.
- `samples-gen.lsp`: makes `samples2.lsp` (values per type, from the IL);
  `compare-<dir>.lsp`: compares one directory's types, run from
  `translate/idiom/fty/<dir>`.

To reproduce: from `translate/`, certify `idiom/fty/gen/gen-fty`, run `acl2 <
idiom/fty/gen/run-typeuse.lsp` (and `run-records.lsp`, `run-ref.lsp`), then
certify `leaves` and the group's book in each directory.
