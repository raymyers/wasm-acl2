#!/usr/bin/env python3
"""Compare two defun-mode outputs of modes-idiom.lsp (one part per line:
("part" (NAME . :MODE) ...)). Usage: modes-diff.py BEFORE AFTER [GUARDED]
GUARDED: optional file with one function name per line (the functions that
declare a :guard), to split the counts by it."""
import re, sys
from collections import Counter

def read(p):
    m = {}
    for name, mode in re.findall(r'\(([^\s()]+) \. :(\w+)\)', open(p).read()):
        m[name] = mode
    return m

b, a = read(sys.argv[1]), read(sys.argv[2])
g = set(open(sys.argv[3]).read().split()) if len(sys.argv) > 3 else set()
both = sorted(set(b) & set(a))
ch = [(n, b[n], a[n]) for n in both if b[n] != a[n]]
print(f"# before: {dict(Counter(b.values()))} ({len(b)}); after: {dict(Counter(a.values()))} ({len(a)})")
print(f"# in both: {len(both)}; changed: {len(ch)}: {dict(Counter((x, y) for _, x, y in ch))}")
if g:
    gb = [n for n in both if n in g]
    print(f"# with a guard: {len(gb)}; their modes after: {dict(Counter(a[n] for n in gb))}, before: {dict(Counter(b[n] for n in gb))}")
    print(f"# changed with a guard: {dict(Counter((x, y) for n, x, y in ch if n in g))}; without: {dict(Counter((x, y) for n, x, y in ch if n not in g))}")
print(f"# only before: {len(set(b) - set(a))}; only after: {len(set(a) - set(b))}")
print("## changed")
for n, x, y in ch:
    print(n, x, "->", y, "(guard)" if n in g else "")
for n in sorted(set(b) - set(a)):
    print("gone", n, b[n])
for n in sorted(set(a) - set(b)):
    print("new", n, a[n])
