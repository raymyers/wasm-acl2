#!/bin/sh
# Print the case heads of every variant syntax declaration in the given
# .spectec files, as an ACL2 list of (type fragment file (head ...)):
#   type      the syntax id, e.g. "instr"
#   fragment  the part after "/" in `syntax instr/num`, or "" for a plain
#             `syntax ref = | ...`
#   file      the basename without .spectec
#   heads     each case's first word, in order: an uppercase head is a
#             constructor ("CONST", "IF", "LABEL_"; the IL's mixop up to its
#             first %), a lowercase one an included type (`| ref`).
# `| ...` (a fragment placeholder) is skipped. The flake writes it next to the
# IL (il/wasm-<v>.fragments.lsp; 2.0 and later): with the style :idiom,
# il2acl2 makes the families of a split variant from it (plan/wasm3-
# translation-refactor T1, T3), as the prototype translate/idiom/fty/gen did.
# Usage: sh spec-fragments.sh specification/wasm-3.0/*.spectec
echo "("
for f in "$@"; do
  awk -v file="$(basename "$f" .spectec)" '
    function flush() {
      if (ty != "" && n > 0) {
        printf "(\"%s\" \"%s\" \"%s\" (", ty, frag, file
        for (i = 1; i <= n; i++) printf "%s\"%s\"", (i > 1 ? " " : ""), h[i]
        printf "))\n"
      }
      ty = ""; n = 0
    }
    function heads(s,   parts, k, m, w) {
      m = split(s, parts, /\|/)
      for (k = 2; k <= m; k++) {
        w = parts[k]; sub(/^[ \t]+/, "", w); sub(/[^A-Za-z0-9_.].*$/, "", w)
        if (w != "" && w != "...") h[++n] = w
      }
    }
    /^(syntax|def|relation|grammar|rule|var|;;)/ || /^[ \t]*$/ { flush() }
    /^syntax[ \t]/ {
      id = $2; frag = ""
      if (index(id, "/") > 0) { frag = substr(id, index(id, "/") + 1); id = substr(id, 1, index(id, "/") - 1) }
      sub(/[^A-Za-z0-9_\x27].*$/, "", id); sub(/[^A-Za-z0-9_].*$/, "", frag)
      ty = id
      rest = $0; if (index(rest, "=") > 0) { heads(substr(rest, index(rest, "=") + 1)) }
      next
    }
    ty != "" && /^[ \t]*\|/ { heads($0) }
    END { flush() }
  ' "$f"
done
echo ")"
