#!/bin/sh
# The idiom output (gen/wasm-3.0-idiom, package W3S) against today's
# (gen/wasm-3.0, W3T): plan/wasm3-translation-refactor T4, both outputs live
# side by side. Run by `make check-3.0-idiom` from translate/tests/sem-3.0,
# with $ACL2 set, both outputs certified and today's 3.0 tests certified.
# 1. The builtins, subtyping and instruction-typing tests, written for W3T,
#    run on W3S (package and include replaced by sed): each must print the
#    line today's output prints.
# 2. The defun-mode of every function must be the one in
#    modes-3.0-idiom.lsp (after a deliberate change of the translator:
#    copy the new file over it, and say in the commit which functions moved).
set -e
T=$(mktemp -d)
G=$(cd ../../gen/wasm-3.0-idiom && pwd)
fail=0
for t in t3-builtins-3.0 t5-subtyping-3.0 t6-instr-typing-3.0; do
  sed -e 's/^(in-package "W3T")//' -e 's|^(include-book "../../gen/wasm-3.0/wasm3")||' \
      -e 's/W3T::/W3S::/g' -e "s|\"typing-oracle-3.0.lsp\"|\"$PWD/typing-oracle-3.0.lsp\"|" $t.lisp > $T/$t.lsp
  printf '(include-book "%s/wasm3")\n(in-package "W3S")\n(ld "%s/%s.lsp")\n' "$G" "$T" "$t" | $ACL2 > $T/$t.out 2>&1 || true
  want=$(grep -E '^T[0-9] .*\(3\.0\)' $t.cert.out | head -1)
  got=$(grep -E '^T[0-9] .*\(3\.0\)' $T/$t.out | head -1)
  if [ -n "$want" ] && [ "$want" = "$got" ]; then echo "idiom: $got"
  else echo "idiom: $t differs from today's output"; echo "  today: $want"; echo "  idiom: $got"; fail=1; fi
done
{ echo "(assign modes-out \"$T/modes.lsp\")"; cat modes-idiom.lsp; } | $ACL2 > $T/modes.out 2>&1 || true
if cmp -s $T/modes.lsp modes-3.0-idiom.lsp; then echo "idiom: $(grep -a 'MODES :guards' $T/modes.out | sed 's/.*MODES/modes/'), as in modes-3.0-idiom.lsp"
else echo "idiom: defun-modes differ from modes-3.0-idiom.lsp (new file: $T/modes.lsp)"; fail=1; fi
[ $fail = 0 ] && rm -rf $T
exit $fail
