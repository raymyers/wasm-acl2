# il2acl2: how SpecTec's IL becomes ACL2

This directory is the translator from SpecTec's elaborated IL
(`translate/il/wasm-3.0.il.sexp`) to the ACL2 books of
`translate/gen/wasm-3.0`. It is not verified
([trust.md](../../trust.md)); this guide is for reading and reviewing it.
Every example below is copied from the checked-in IL and the generated
output.

## Pipeline

`make -C translate gen` runs `run.lsp` in ACL2:

| Stage | File | What it does |
|---|---|---|
| read | `read.lisp` | Reads the IL with the ACL2 reader. Identifiers are strings; node heads are symbols compared by name. |
| check | `schema.lisp`, `top.lisp` | Checks every form against the IL schema of the pinned SpecTec. An unknown form is an error, so a SpecTec upgrade that changes the IL stops here. |
| names | `mangle.lisp` | Maps SpecTec identifiers to ACL2 names (rules in its header). The mapping is injective. |
| specialize | `specialize.lisp` | Removes function-valued parameters: `$f(def $g)` becomes a copy `f.g`. |
| compile (phase 1) | `compile.lisp`, driven by `gen-phase1` in `emit.lisp` | Turns each IL form into ACL2 events, using the config. |
| rule heads | `idiom.lisp` | Rewrites the leading shape tests of each function into `case-match` patterns, and tidies the bodies. Works on compiled events. |
| types | `fty.lisp` (`fty-idiom`) | Makes an FTY type for each syntax definition and guards for the functions. |
| print (phase 2) | `emit.lisp` (`gen-phase2`) | Writes one book per spec file, in the package `W3T`. |

There are two phases because the package `W3T` imports ACL2's exports
minus every name the generated code defines; the set of names is known
only after compiling. Phase 1 writes `package.lsp`, the run script loads
it, and phase 2 prints the books in that package.

`spec-decls.sh`, `spec-fragments.sh` and `spec-vars.sh` read facts from the
SpecTec source that the IL does not keep (which file a definition is in,
the syntax fragments, the declared meta-variables). `admit-write.lsp`
rewrites `config/wasm-3.0-admit.lsp`.

## Values

| SpecTec | ACL2 value |
|---|---|
| `nat`, `int`, `rat` | integer or rational |
| `bool` | `t` or `nil` |
| `text` | string |
| list `x*` | true list |
| option `x?` | `nil`, or a one-element list `(x)` |
| tuple | list of the components |
| variant case `TAG a b` | `(:TAG a b)` |
| a single case with no atom (`%`, a newtype such as `u32`) | its payload, unwrapped |
| record `{F a, G b}` | `(:%REC (:F . a) (:G . b))`, fields in declaration order |

A relation or function that can fail returns `nil` for failure and
`(list result)` for success, so that an empty result is not confused with
failure.

## Names

`mangle.lisp` gives the rules. In short: letters are upcased; `'` becomes
`-PRIME`, `*` becomes `-STAR`, `?` becomes `-OPT`. When two identifiers
differ only in case, the lowercase one keeps the plain name and the other
gets `^` and a case mask (`C` next to `c` is `C^U`). A type `t` has the
recognizer `T-P`, a function `$f` is `$F`, a relation keeps its name, a
grammar `G` is `GRAM/G`.

The translator makes helper functions, named after the function they
belong to with a suffix and a counter:

| Suffix | Role |
|---|---|
| `/R-<rule>` | one rule of a relation |
| `/ITERn` | an iterated expression (a map over a list) |
| `/MATCHn` | an iterated pattern, matched element by element |
| `/SEARCHn` | a search for a split point of a list pattern `A ++ B` |
| `/PREFIXn` | the longest prefix whose elements match a pattern |
| `/ALLn`, `/MAPn`, `/UPTOn` | an iterated premise: checked for every element, computing outputs, or counted |
| `/SOMEn` | a search for one element of a list that makes the rest hold |
| `/REPn` | a repetition in a grammar |
| `/SPLIT`, `/OUT<i>`, `/ENUM<i>`, `/W` | another mode of a relation (see Relations) |
| `/%FUEL`, `/%F` | the fuel-taking version of a closure or of a fuel group |

Temporaries are `%T<n>`; formals without a spec name are `%A<n>`.

## Syntax definitions

A syntax definition becomes an FTY type; the type's recognizer `NAME-P`
is what the rules call.

```
(typ "limits"
  (inst (variant
    (case "[%..%]" (tup (bind "u64" (var "u64")) (bind "u64?" (iter (var "u64") opt)))))))
```

```lisp
(FTY::DEFTAGSUM LIMITS :LAYOUT :LIST :XVAR SELF
                (:[%..%] ((U64 U64) (U64-OPT U64-OPT))))
```

Which FTY form a definition gets is listed at the top of `fty.lisp`: a
variant is a `deftagsum`, a record a one-product `defflexsum`, an alias a
`deffixtype`. A field whose type has arguments (`num_(numtype)`) is left
untyped and checked by a `:require`. A type that needs an example value
takes it from `config/wasm-3.0-witness.lsp`.

## Functions

Each clause is tried in order; the argument patterns become tests and
bindings.

```
(def "min" (exp "nat" nat) (exp "nat" nat) nat
  (clause (exp "i" nat) (exp "j" nat) (exp (var "i")) (exp (var "j"))
    (var "i")
    (if (cmp le nat (var "i") (var "j"))))
  (clause (exp "i" nat) (exp "j" nat) (exp (var "i")) (exp (var "j"))
    (var "j")
    else))
```

```lisp
(DEFUN $MIN (I J)
  (DECLARE (XARGS :GUARD (AND (NATP I) (NATP J))))
  (COND ((<= I J) I) (T J)))
```

A clause with a list pattern becomes a `case-match`:

```
(def "sum" (exp "_" (iter nat list)) nat
  (clause (exp (list)) (num (nat 0)))
  (clause (exp "n" (var "n")) (exp "n'*" (iter (var "n") list))
    (exp (cat (list (var "n")) (iter (var "n'") list (dom "n'" (var "n'*")))))
    (bin add nat (var "n") (call "sum" (exp (iter (var "n'") list (dom "n'" (var "n'*"))))))))
```

```lisp
(DEFUN $SUM (%A0)
  (DECLARE (XARGS :RULER-EXTENDERS :ALL))
  (CASE-MATCH %A0
    (NIL 0)
    (& (CAR (CASE-MATCH %A0
              ((N . N-PRIME-STAR)
               (AND (TRUE-LISTP N-PRIME-STAR)
                    (LIST (+ N ($SUM N-PRIME-STAR))))))))))
```

A function the spec declares without clauses is a builtin: it is
hand-written in `translate/rt/`, and the config says which ones.

## Relations

A relation becomes one function per rule plus one function that tries the
rules in order. How a relation is called is its *mode* (header of the
Relations section in `compile.lisp`):

| Mode | Function | Meaning |
|---|---|---|
| `:check` | `R(all components)` | `t` iff some rule applies |
| `:fun` | `R(inputs)` | `(list output)` of the first rule that applies; the last component is the output |
| `:closure` | `R(x)` | the normal form of iterating a step relation, bounded by `(%FUEL)` |
| `:split` | `R/SPLIT` | the output is the second half of the last component |
| `(:out i ...)` | `R/OUT<i>...` | the components at these positions are outputs; made when a premise needs it |
| enumeration | `R/ENUM<i>` | every output `i` that some rule gives |
| `(:given v ...)` | `R/W` | as `:fun`, with the named rule variables as extra inputs |

The mode of each relation is inferred: `:fun` is tried, and a relation
whose rules do not all compile that way becomes `:check`.

A rule's conclusion is matched against the inputs, its premises run in an
order in which each one's inputs are bound, and its result is tagged with
the rule's name (`%RULE`, a macro that returns its second argument).

An execution rule, in mode `:fun`:

```
(rule "select-true"
  (exp "val_1" (var "val")) (exp "val_2" (var "val"))
  (exp "c" (var "num_" (exp (case "I32" (tup)))))
  (exp "t*?" (iter (iter (var "valtype") list) opt))
  "%~>%"
  (tup
    (list (sub (var "val") (var "instr") (var "val_1"))
          (sub (var "val") (var "instr") (var "val_2"))
          (case "CONST" (tup (case "I32" (tup)) (var "c")))
          (case "SELECT" (iter (iter (var "t") list (dom "t" (var "t*"))) opt (dom "t*" (var "t*?")))))
    (list (sub (var "val") (var "instr") (var "val_1"))))
  (if (cmp ne bool (proj (uncase (var "c") "%") 0) (num (nat 0)))))
```

```lisp
(DEFUN STEP_PURE/R-SELECT-TRUE (%A0)
  (CASE-MATCH %A0
    ((VAL_1 VAL_2 (:CONST (:I32) C) (:SELECT T-STAR-OPT))
     (AND (VAL-P VAL_1)
          (VAL-P VAL_2)
          (OR (NULL T-STAR-OPT)
              (AND (CONSP T-STAR-OPT) (NULL (CDR T-STAR-OPT))))
          (NOT (EQUAL C 0))
          (LIST (%RULE "Step_pure/select-true" (LIST VAL_1)))))))
```

The pattern is the conclusion's left side; the type tests come from the
declared types of the variables; the premise is the last test.

A premise that is another relation is a call. In `:fun` mode the callee's
output is bound:

```
(rule "pure" ... "%~>%"
  (tup (case "%;%" (tup (var "z") (iter (var "instr") list ...)))
       (case "%;%" (tup (var "z") (iter (var "instr'") list ...))))
  (rule "Step_pure" "%~>%" (tup (iter (var "instr") list ...) (iter (var "instr'") list ...))))
```

```lisp
(DEFUN STEP/R-PURE (%A0)
 (CASE-MATCH %A0
  ((:|%;%| Z INSTR-STAR)
   (AND (TRUE-LISTP INSTR-STAR)
        (LET* ((%T1 (STEP_PURE INSTR-STAR)))
          (AND %T1
               (LET* ((INSTR-PRIME-STAR (CAR %T1)))
                 (AND (TRUE-LISTP INSTR-PRIME-STAR)
                      (LIST (%RULE "Step/pure"
                                   (LIST :|%;%| Z INSTR-PRIME-STAR)))))))))))
```

A validation rule, in mode `:check`, with an iterated premise over an
option:

```
(rel "Limits_ok" "%|-%:%" ...
  (rule "" (exp "C" (var "context")) (exp "n" (var "n")) (exp "m?" (iter (var "m") opt)) (exp "k" nat)
    "%|-%:%"
    (tup (var "C")
         (case "[%..%]" (tup (case "%" (tup (var "n")))
                             (iter (case "%" (tup (var "m"))) opt (dom "m" (var "m?")))))
         (var "k"))
    (if (cmp le nat (var "n") (var "k")))
    (iter (if (bin and bool (cmp le nat (var "n") (var "m")) (cmp le nat (var "m") (var "k"))))
          opt (dom "m" (var "m?")))))
```

```lisp
(DEFUN LIMITS_OK/R0 (C^U %A1 K)
  (DECLARE (IGNORABLE C^U))
  (CASE-MATCH %A1
    ((:[%..%] N %T1)
     (AND (OR (NULL %T1) (AND (CONSP %T1) (NULL (CDR %T1))))
          (LET* ((%T2 (IF %T1 (LET* ((M (CAR %T1))) (LIST (LIST M))) (LIST NIL))))
            (AND %T2
                 (LET* ((M-OPT (IF (CAR %T2) (LIST (CAR (CAR %T2))) NIL)))
                   (AND (<= N K)
                        (OR (NOT M-OPT)
                            (LET* ((M (CAR M-OPT)))
                              (AND (<= N M) (<= M K) T)))
                        (LIST (%RULE "Limits_ok/" T))))))))))

(DEFUN LIMITS_OK (%A0 %A1 %A2) (IF (LIMITS_OK/R0 %A0 %A1 %A2) T NIL))
```

A relation with a reflexive and a transitive rule over a step relation is
a closure, compiled to a loop with fuel:

```lisp
(DEFUN STEPS (%A0) (STEPS/%FUEL (%FUEL) %A0))

(DEFUN STEPS/%FUEL (%FUEL %A0)
 ...
 (IF (ZP %FUEL)
     NIL
   (LET ((%R (STEP %A0)))
     (IF %R (STEPS/%FUEL (1- %FUEL) (CAR %R))
       (LIST %A0)))))
```

So `STEPS` has no result when the fuel runs out, where the spec's relation
has no bound.

Recursive groups of relations terminate by a generated size check before
each recursive premise, or by a depth bound for the groups the config
lists under `:fuel` (measures: "Measures for cliques" in `compile.lisp`).

## Grammars

A grammar `G` becomes `GRAM/G(%S, ...)`, a parser on the byte list `%S`
that returns `(list value rest)` or `nil`. Productions are tried in order;
repetition is greedy. A grammar with grammar parameters is inlined at each
use.

```
(gram "Blimits" ...
  (prod (exp "n" (var "n"))
    (seq (seq (num 0x00)) (seq (attr (case "%" (tup (var "n"))) (var "Bu64"))))
    (tup (case "I32" (tup)) (case "[%..%]" (tup (case "%" (tup (var "n"))) (opt)))))
  ...)
```

```lisp
(DEFUN GRAM/BLIMITS (%S)
  (OR (AND (CONSP %S)
           (EQUAL (CAR %S) 0)
           (LET* ((%T0 (CDR %S)) (%T2 (GRAM/BU64 %T0)))
             (AND %T2
                  (<= (ACL2::LEN (CADR %T2)) (ACL2::LEN %T0))
                  (LET* ((N (CAR %T2)))
                    (LIST (%RULE "Blimits/#1"
                                 (LIST (LIST :I32) (LIST :[%..%] N NIL)))
                          (CADR %T2))))))
      ...))
```

The test that the rest is no longer than the input is there for
termination.

## Inside the compiler

Three data shapes run through `compile.lisp`:

- **`cx`**, the compilation context: an alist threaded through every
  function. It holds the name table (`:tbl`), the function being compiled
  (`:fn`), the counter for fresh names (`:n`), the helper functions made
  so far (`:aux`), the errors (`:errs`), the modes of the relations
  (`:modes`) and the config entries.
- **`env`**: maps SpecTec variable names to the ACL2 term holding their
  value. A variable not in `env` is unbound; whether a premise can run,
  and whether an equation is a test or a binding, is decided from that.
- **steps**: a list of `(:test term)`, `(:bind var . term)` and
  `(:choose ...)` (a search point). `build-steps` turns steps into nested
  `and` and `let*`. Patterns and premises compile to steps.

Generated names are not symbols while compiling: they are markers
`(:%gen-sym . "NAME")`, made by `gsym`, and become symbols of the output
package when the books are printed.

A construct the compiler cannot translate is recorded in `:errs`. The
form is then written as an explicit stub and listed in the header of
`wasm3.lisp`, next to the builtins and overrides; nothing is dropped
silently. The current output has no stubs (`make check` prints the
count).

## Where the translation is not literal

`translate/config/wasm-3.0.lsp` lists every place where the output is not
what the general scheme above would give, each with its reason;
[trust.md](../../trust.md) groups them. Comments in the translator that
name a config key (`:search-start`, `:fuel`, `:tests-first`, ...) refer to
those entries.

## Reviewing a change

The output is a deterministic function of the IL, the config and the
translator, and `make -C translate check` regenerates it twice and
compares. To see what a change to the translator does, keep a copy of
`translate/gen/wasm-3.0` and diff the regenerated books against it.
