import sys,glob,os,re
from collections import Counter
def forms(path):
    s=open(path).read(); out=[]; i=0; n=len(s); depth=0; start=None
    while i<n:
        c=s[i]
        if c==';': 
            while i<n and s[i]!='\n': i+=1
            continue
        if c=='"':
            i+=1
            while s[i]!='"':
                if s[i]=='\\': i+=1
                i+=1
        elif c=='|':
            i+=1
            while s[i]!='|': i+=1
        elif c=='(':
            if depth==0: start=i
            depth+=1
        elif c==')':
            depth-=1
            if depth==0: out.append(' '.join(s[start:i+1].split()))
        i+=1
    return out
old,new=sys.argv[1],sys.argv[2]
tot_o=tot_n=0; only_o=[]; only_n=[]
for f in sorted(glob.glob(old+'/[0-5]_*.lisp')):
    b=os.path.basename(f); O=forms(f); N=forms(new+'/'+b)
    co,cn=Counter(O),Counter(N)
    only_o+= [(b,x) for x in (co-cn).elements()]; only_n+=[(b,x) for x in (cn-co).elements()]
    tot_o+=len(O); tot_n+=len(N)
def head(x): return ' '.join(x.split()[:3])[:70]
print('forms old',tot_o,'new',tot_n,'only old',len(only_o),'only new',len(only_n))
print('only-old heads',Counter(x.split()[0] for b,x in only_o))
print('only-new heads',Counter(x.split()[0] for b,x in only_n))
for b,x in only_o:
    if not x.startswith('(%TRY-GUARDS-T') and not x.startswith('(%TRY-LOGIC-T'): print('OLD?',b,head(x))
for b,x in only_n:
    if x.startswith('(%TRY') or x.startswith('(INCLUDE'): print('NEW',b,x[:160])
# old forms: names
names=[re.search(r'\(DEFUN (\S+)',x).group(1) for b,x in only_o if x.startswith('(%TRY-LOGIC-T')]
print('old logic events',len(names),names[:8])
