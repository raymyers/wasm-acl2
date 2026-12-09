#!/bin/sh
# Compare two runs of spec-test-3 (run-all-3.0.sh) command by command.
#   sh compare.sh A B      (A, B: results directories, e.g. results-3.0 and
#                           results-3.0-idiom under translate/tests/spec/)
# For each script in A/NAMES: the T7-CMD lines (kind, pass) of both runs in
# order, with the T7-FAIL detail of failures. Prints the scripts whose
# sequences differ and a count of commands whose result differs.
a=$1; b=$2
cmds() { sed 's/^.*!>*//' "$1" | grep -a '^T7-\(CMD\|FAILKIND\|TRY\) ' ; }
ta=$(mktemp); tb=$(mktemp)
same=0; diffs=0
for n in $(cat "$a/NAMES"); do
  cmds "$a/$n.out" > $ta; cmds "$b/$n.out" > $tb
  if cmp -s $ta $tb; then same=$((same + 1))
  else diffs=$((diffs + 1)); echo "DIFFERS $n: $(diff $ta $tb | grep -c '^[<>] T7-CMD') T7-CMD lines"
  fi
done
rm -f $ta $tb
echo "scripts with identical command results: $same; differing: $diffs"
