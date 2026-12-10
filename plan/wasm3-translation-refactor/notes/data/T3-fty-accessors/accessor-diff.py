# Forms of the S3b idiom output against S4's, with each FTY accessor read
# (R->F x) of S4 mapped back to (%GET-FIELD x :F); the map is read from S4's
# bridge theorems (R->F-IS-GET-FIELD). Usage: accessor-diff.py S3B-DIR S4-DIR
import sys, glob, os, re
sys.setrecursionlimit(1000000)
from collections import Counter
def tokens(s):
    i=0; n=len(s); out=[]
    while i<n:
        c=s[i]
        if c.isspace(): i+=1; continue
        if c==';':
            while i<n and s[i]!='\n': i+=1
            continue
        if c in '()': out.append(c); i+=1; continue
        if c=="'": out.append("'"); i+=1; continue
        j=i
        while j<n and not s[j].isspace() and s[j] not in '();':
            if s[j]=='|':
                j+=1
                while s[j]!='|': j+=1
            if s[j]=='"':
                j+=1
                while s[j]!='"':
                    if s[j]=='\\': j+=1
                    j+=1
            j+=1
        out.append(s[i:j]); i=j
    return out
def parse(ts):
    stack=[[]]
    for t in ts:
        if t=='(': stack.append([])
        elif t==')': x=stack.pop(); stack[-1].append(x)
        else: stack[-1].append(t)
    return stack[0]
def show(x): return '('+' '.join(show(y) for y in x)+')' if isinstance(x,list) else x
def bridges(forms, acc):
    for f in forms:
        if isinstance(f,list):
            if len(f)>2 and f[0]=='DEFTHM' and isinstance(f[1],str) and f[1].endswith('-IS-GET-FIELD'):
                eq=f[2][2]; acc[eq[1][0]]=eq[2][2]
            if f and f[0]=='ENCAPSULATE': bridges(f,acc)
def unmap(x,m):
    if isinstance(x,list):
        if len(x)==2 and isinstance(x[0],str) and x[0] in m: return ['%GET-FIELD',unmap(x[1],m),m[x[0]]]
        return [unmap(y,m) for y in x]
    return x
a,b=sys.argv[1],sys.argv[2]
P={os.path.basename(f):parse(tokens(open(f).read())) for f in glob.glob(b+'/[0-5]_*.lisp')}
m={}
for fs in P.values(): bridges(fs,m)
only_a=only_b=0; changed=0; heads=Counter(); odd=[]
for name,fs in sorted(P.items()):
    A=Counter(show(f) for f in parse(tokens(open(a+'/'+name).read())))
    B=Counter(show(unmap(f,m)) for f in fs)
    changed+=sum(1 for f in fs if show(f)!=show(unmap(f,m)))
    for x in (A-B).elements(): only_a+=1; odd.append(('S3b',name,x[:150]))
    for x in (B-A).elements():
        only_b+=1; heads[x.split()[0]]+=1
        if not x.startswith('(ENCAPSULATE'): odd.append(('S4',name,x[:150]))
print('accessors',len(m),'forms with an accessor',changed,'only in S3b',only_a,'only in S4 (after mapping)',only_b,dict(heads))
for o in odd[:20]: print(*o)
