#!/usr/bin/env python3
"""List the functions of the idiom output that declare a signature :guard
(T3 S3c): a DEFUN whose IGNORABLE declaration is followed by (DECLARE
(XARGS :GUARD ...)). Usage, from translate/:
  python3 <this> gen/wasm-3.0-idiom > guarded.txt"""
import glob, os, re, sys
d = sys.argv[1] if len(sys.argv) > 1 else 'gen/wasm-3.0-idiom'
names = set()
pat = re.compile(r'\(DEFUN ([^\s()]+) \([^)]*\)\s*\(DECLARE \(IGNORABLE[^)]*\)\)\s*\(DECLARE \(XARGS :GUARD')
for f in sorted(glob.glob(os.path.join(d, '[0-9]*.lisp'))):
    names.update(pat.findall(open(f).read()))
for n in sorted(names):
    print(n)
