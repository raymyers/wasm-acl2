#!/bin/sh
# T0: run gates in a git worktree at the commit under test, with a given ACL2,
# timing each. Run inside `nix develop` (JSCL, node, Playwright for the demo).
#   sh run-gates.sh <worktree> <acl2 store path> <log dir> [gate ...]
# Gates: make-all translate-check translate-check-3.0 engine-check
#        spec-results demo-check (default: all, in that order).
# The demo's conformance check compares node with ACL2's spec-test-3 results
# (translate/tests/spec/results-3.0, not checked in): spec-results regenerates
# them for the demo's scripts (CONF_ALL in demo/Makefile) with this ACL2,
# from the data-3.0 copied into the worktree.
W=$1 N=$2 L=$3; shift 3
gates=${*:-make-all translate-check translate-check-3.0 engine-check spec-results demo-check}
mkdir -p "$L"
export ACL2=$N/bin/acl2 ACL2_SYSTEM_BOOKS=$N/share/acl2/books CERT=$N/share/acl2/books/build/cert.pl
M="ACL2=$ACL2 CERT=$CERT JOBS=8"
spec_results() {
  $CERT --acl2 $ACL2 tests/spec/t7-lib-3.0 || return 1
  cd tests/spec && mkdir -p results-3.0
  sed -n 's/^CONF_ALL *:= *\$(CONF_QUICK) *//p; s/^CONF_QUICK *:= *//p' ../../../demo/Makefile | tr ' ' '\n' | grep . |
    xargs -P 8 -I{} sh -c '{ echo "(assign t7-name \"{}\")"; cat run-one-3.0.lsp; } |
      timeout -k 30 600 "$ACL2" > "results-3.0/{}.out" 2>&1; echo "T7-EXIT $?" >> "results-3.0/{}.out"'
  grep -H T7-EXIT results-3.0/*.out
}
for g in $gates; do
  s=$(date +%s)
  case $g in
    make-all) (cd "$W" && make all $M) ;;
    translate-check) (cd "$W" && make -C translate check $M) ;;
    translate-check-3.0) (cd "$W" && make -C translate check-3.0 $M) ;;
    engine-check) (cd "$W" && make -C engine check $M) ;;
    spec-results) (cd "$W/translate" && spec_results) ;;
    demo-check) (cd "$W" && make -C demo check) ;;
  esac > "$L/$g.log" 2>&1
  echo "$g rc=$? $(($(date +%s)-s))s" >> "$L/summary.txt"
done
