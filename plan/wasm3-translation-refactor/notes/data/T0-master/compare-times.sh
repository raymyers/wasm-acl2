#!/bin/sh
# Per-book certification times, ACL2 8.7 against ACL2 master, from the cert.pl
# logs of the two gate runs (run-gates.sh writes them). Prints the books whose
# time differs by more than 1 s and 25 %, then the totals per gate.
#   sh compare-times.sh <logs-8.7> <logs-master>
A=$1 B=$2
T=$(mktemp -d)
for g in make-all translate-check translate-check-3.0 engine-check; do
  for side in A B; do
    eval dir=\$$side
    sed -n 's|.*Built .*/t0-[^/]*/\(.*\)\.cert (\([0-9.]*\)s).*|\1 \2|p' $dir/$g.log | sort > $T/$side
  done
  join $T/A $T/B | awk -v g=$g '
    { a+=$2; b+=$3; n++
      d=$3-$2; if ((d>1||d<-1) && ($2==0 || d/$2>0.25 || d/$2<-0.25)) printf "  %-60s %8.1f %8.1f\n", $1, $2, $3 }
    END { printf "%s: %d books, sum of book times 8.7 %.0f s, master %.0f s\n", g, n, a, b }'
done
rm -r $T
