#!/bin/sh
# Run tests/sem-3.0's builtins, subtyping and typing books against the idiom
# output (package W3S) instead of today's: from translate/tests/sem-3.0 in
# `nix develop`, with gen/wasm-3.0-idiom certified. Prints each book's line.
set -e
T=$(mktemp -d)
G=$(cd ../../gen/wasm-3.0-idiom && pwd)
for t in t3-builtins-3.0 t5-subtyping-3.0 t6-instr-typing-3.0; do
  sed -e 's/^(in-package "W3T")//' -e 's|^(include-book "../../gen/wasm-3.0/wasm3")||' \
      -e 's/W3T::/W3S::/g' -e "s|\"typing-oracle-3.0.lsp\"|\"$PWD/typing-oracle-3.0.lsp\"|" $t.lisp > $T/$t.lsp
  printf '(include-book "%s/wasm3")\n(in-package "W3S")\n(ld "%s/%s.lsp")\n' "$G" "$T" "$t" | $ACL2 > $T/$t.out 2>&1
  grep -A1 -E '^T[0-9]' $T/$t.out | head -2
done
