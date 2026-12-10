#!/bin/sh
# Time spec-test-3 scripts one at a time on both outputs (from tests/spec/,
# in the dev shell, after make spec SPEC=3.0 [STYLE=idiom] certified both
# drivers). "none" has no data file: it measures loading the driver.
#   [STYLES="today idiom"] sh time-scripts.sh NAME...
for n in "$@"; do
  for st in ${STYLES:-today idiom}; do
    if [ $st = idiom ]; then pkg=W3S; lib=t7-lib-3.0-idiom; else pkg=W3T; lib=t7-lib-3.0; fi
    t=$(mktemp)
    out=$({ echo "(assign t7-name \"$n\")"
            sed -e "s/\"W3T\"/\"$pkg\"/" -e "s/\"t7-lib-3\.0/\"$lib/g" run-one-3.0.lsp; } |
          /usr/bin/time -p -o "$t" "$ACL2" 2>&1)
    echo "$n $st real $(awk '/^real/ {print $2}' "$t") user $(awk '/^user/ {print $2}' "$t") s, $(echo "$out" | grep -a -c 'T7-CMD .* T$') of $(echo "$out" | grep -a -c 'T7-CMD') pass"
    rm -f "$t"
  done
done
