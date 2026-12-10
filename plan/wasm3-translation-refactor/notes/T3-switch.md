# The style switch

- Feeds plan item: T3, "Emit the chosen style from `il2acl2`, behind a
  switch", stage S1
- Date: 2026-12-08
- Repo commit: `85c6d47` plus the commit that adds this note
- Status: final

## Summary

`make gen SPEC=3.0 STYLE=idiom` runs the translator with `:style :idiom` in
its target. That writes `gen/wasm-3.0-idiom/` in package `W3S`, next to
today's `gen/wasm-3.0/` (package `W3T`), so both can be loaded together
and compared. Phase 1 records the style in the compilation context
(`:style`), where the later stages branch on it. For now the idiom output
is today's output: every file is identical once `W3T` is replaced by `W3S`.

## Measured

- The idiom output certifies (`cert.pl gen/wasm-3.0-idiom/wasm3`): 5 min
  11 s.
- Gates: `make check` passes (the 1.0 output regenerates unchanged and the
  translator is deterministic). `make check-3.0` passes in 5 min 15 s,
  with the same results as before: numerics 8724/8724, SIMD 1008/1008, 480
  relaxed, builtins 26/26, subtyping 46/46, typing 24/24, 0 stubs. The
  default output is unchanged, so the engine check is not needed.

## Changes

- `translate/Makefile`: `STYLE ?=`; with `STYLE=idiom`, `PKG := W<major>S`,
  `GEN := gen/wasm-<v>-idiom`, and `:style :idiom` added to the target.
- `il2acl2/emit.lisp`: `:style` documented with the target's fields;
  `gen-phase1-1` adds `(:style . <style>)` to the context.
- `.gitignore`: `translate/gen/wasm-3.0-idiom/`, like the other 3.0 output.

## Observation

`gen/wasm-3.0/` in this checkout still holds `1_0-syntax_profiles.lisp`
from an older run: the translator no longer writes it and `wasm3.lisp`
doesn't include it. `gen/` for 3.0 is not checked in, so it only matters
to someone reading that directory. A clean regeneration (`rm -rf
gen/wasm-3.0` first) would drop it.
