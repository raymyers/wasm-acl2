#!/usr/bin/env python3
"""List the functions of the idiom output whose guard comes from their
formals' types (T3 S3d): the guarded DEFUNs inside (%TRY-GUARDED-T secs ev
:HELPER). Usage, from translate/:
  python3 <this> gen/wasm-3.0-idiom > helpers.txt"""
import glob, os, re, sys
d = sys.argv[1] if len(sys.argv) > 1 else 'gen/wasm-3.0-idiom'
pat = re.compile(r'\(DEFUN ([^\s()]+) \([^)]*\)\s*\(DECLARE \(IGNORABLE[^)]*\)\)\s*\(DECLARE \(XARGS :GUARD')

def forms(text):
    # top-level forms (strings and comments ignored for paren counting)
    i, n, depth, start, out = 0, len(text), 0, None, []
    while i < n:
        c = text[i]
        if c == ';':
            while i < n and text[i] != '\n': i += 1
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
        elif c == '|':
            i += 1
            while i < n and text[i] != '|': i += 1
        elif c == '(':
            if depth == 0: start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0: out.append(text[start:i + 1])
        i += 1
    return out

names = set()
for f in sorted(glob.glob(os.path.join(d, '[0-9]*.lisp'))):
    for fm in forms(open(f).read()):
        if fm.startswith('(%TRY-GUARDED-T') and re.search(r':HELPER\)\s*$', fm):
            names.update(pat.findall(fm))
for n in sorted(names):
    print(n)
