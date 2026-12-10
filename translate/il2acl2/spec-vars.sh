#!/bin/sh
# Print the meta-variable declarations of the given .spectec files
# (`var l : labelidx`) as an ACL2 list of (var type file), file the basename
# without .spectec, in file order. The flake writes it next to the IL
# (il/wasm-<v>.vars.lsp; 2.0 and later): with the style :idiom, il2acl2 names
# an FTY field after the spec's variable for its type (l* for labelidx*;
# plan/wasm3-translation-refactor T3). A type's first variable counts.
echo "("
for f in "$@"; do
  b=$(basename "$f" .spectec)
  sed -n -E 's/^var[[:space:]]+([A-Za-z0-9_]+)[[:space:]]*:[[:space:]]*([A-Za-z0-9_]+).*/\1 \2/p' "$f" |
    while read -r v ty; do echo "(\"$v\" \"$ty\" \"$b\")"; done
done
echo ")"
