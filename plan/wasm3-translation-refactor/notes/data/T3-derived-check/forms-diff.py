#!/usr/bin/env python3
"""Top-level forms of two idiom outputs, compared as text (whitespace
normalized). Usage: forms-diff.py OLD-DIR NEW-DIR
Prints the counts, and every form that is in one output only, by its head
and function name. For T3 L2: the forms only in the old output must be the
check variant's functions, the forms only in the new one the derived check."""
import sys, glob, os, re
from collections import Counter

def forms(path):
    s = open(path).read(); out = []; i = 0; n = len(s); depth = 0; start = None
    while i < n:
        c = s[i]
        if c == ';':
            while i < n and s[i] != '\n': i += 1
            continue
        if c == '"':
            i += 1
            while s[i] != '"':
                if s[i] == '\\': i += 1
                i += 1
        elif c == '|':
            i += 1
            while s[i] != '|': i += 1
        elif c == '(':
            if depth == 0: start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0: out.append(' '.join(s[start:i + 1].split()))
        i += 1
    return out

def name(x):
    m = re.search(r'\(DEFUN (\S+)', x)
    if m: return m.group(1)
    return x.split()[-1].rstrip(')')

old, new = sys.argv[1], sys.argv[2]
tot_o = tot_n = 0; only_o = []; only_n = []
for f in sorted(glob.glob(old + '/[0-5]_*.lisp')):
    b = os.path.basename(f); O = forms(f); N = forms(new + '/' + b)
    co, cn = Counter(O), Counter(N)
    only_o += [(b, x) for x in (co - cn).elements()]; only_n += [(b, x) for x in (cn - co).elements()]
    tot_o += len(O); tot_n += len(N)
print('forms: old', tot_o, 'new', tot_n, '; only old', len(only_o), '; only new', len(only_n))
print('only old, by head:', dict(Counter(x.split()[0] for b, x in only_o)))
print('only new, by head:', dict(Counter(x.split()[0] for b, x in only_n)))
on = [name(x) for b, x in only_o]
other = sorted(set(n for n in on if not (n == 'STEP_READ' or (n.startswith('STEP_READ/') and not n.startswith('STEP_READ/SPLIT')))))
print('only old, not of the check variant of Step_read:', other)
print('only old, defuns of rule functions STEP_READ/R-*:', len(set(n for b, x in only_o if '(DEFUN ' in x for n in [name(x)] if n.startswith('STEP_READ/R-'))))
print('only old, defuns of helpers:', len(set(n for b, x in only_o if '(DEFUN ' in x for n in [name(x)] if n.startswith('STEP_READ/') and not n.startswith('STEP_READ/R-'))))
for b, x in only_n: print('NEW', b, x)
