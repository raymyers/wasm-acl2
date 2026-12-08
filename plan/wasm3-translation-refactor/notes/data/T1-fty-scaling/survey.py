import re, sys, collections
def tok(s):
    return re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+', s)
def parse(ts, i=0):
    out=[]
    while i < len(ts):
        t=ts[i]
        if t=='(':
            sub,i=parse(ts,i+1); out.append(sub)
        elif t==')':
            return out,i+1
        else:
            out.append(t[1:-1] if t.startswith('"') else t); i+=1
    return out,i
forms,_=parse(tok(open(sys.argv[1]).read()))
typs=[]
for f in forms:
    if f[0]=='typ': typs.append((f,False))
    elif f[0]=='rec':
        for g in f[1:]:
            if g[0]=='typ': typs.append((g,True))
C=collections.Counter(); ex=collections.defaultdict(list)
def walk_ty(t, name):
    if isinstance(t,str): C['prim:'+t]+=1; return
    h=t[0]
    if h=='iter':
        it=t[2] if isinstance(t[2],str) else t[2][0]
        inner=t[1]
        C['iter:'+it]+=1
        if isinstance(inner,list) and inner[0]=='iter':
            k='iter:'+it+'-of-iter:'+(inner[2] if isinstance(inner[2],str) else inner[2][0]); C[k]+=1; ex[k].append(name)
        walk_ty(inner,name)
    elif h=='var':
        if len(t)>2: C['var-with-args']+=1; ex['var-with-args'].append(name+':'+t[1])
    elif h=='tup':
        for b in t[1:]: walk_ty(b[2],name)
for f,rec in typs:
    name=f[1]; rest=f[2:]
    params=[p for p in rest if isinstance(p,list) and p[0] in('exp','typ') and isinstance(p[1],str) and p[0]!='inst']
    insts=[p for p in rest if isinstance(p,list) and p[0]=='inst']
    if params: C['parameterized']+=1; ex['parameterized'].append(name+str([p[0] for p in params])+' insts=%d'%len(insts))
    if len(insts)>1: C['multi-inst']+=1
    for ins in insts:
        dt=ins[-1]; k=dt[0]; C['deftyp:'+k]+=1
        if ins[1:-1] and any(isinstance(a,list) and a[0] in('exp','typ') and not isinstance(a[1],str) for a in ins[1:-1]): C['inst-with-args']+=1
        if k=='variant':
            for c in dt[1:]:
                if len(c)>3: C['case-with-prems']+=1; ex['case-with-prems'].append(name+'.'+c[1])
                tag=c[1]
                if re.fullmatch(r'%*',tag): C['atom-free-case']+=1; ex['atom-free-case'].append(name)
                walk_ty(c[2],name)
        elif k=='struct':
            for fl in dt[1:]: walk_ty(fl[2],name)
        elif k=='alias': walk_ty(dt[1],name)
print(len(typs),'types')
for k,v in sorted(C.items()): print(f'{v:5} {k}')
for k in ex: print(k, ':', sorted(set(ex[k]))[:40])

if len(sys.argv)>2:
    want=sys.argv[2]
    def show(t):
        if isinstance(t,str): return t
        return '('+' '.join(show(u) for u in t)+')'
    shapes=collections.Counter(); prem=[]
    for f,rec in typs:
        if f[1]!=want: continue
        for ins in [p for p in f[2:] if isinstance(p,list) and p[0]=='inst']:
            for c in ins[-1][1:]:
                ty=c[2]
                comps=[b[2] for b in ty[1:]] if isinstance(ty,list) and ty[0]=='tup' else [ty]
                for t in comps: shapes[show(t)]+=1
                if len(c)>3: prem.append((c[1], [show(p) for p in c[3:]]))
    for k,v in shapes.most_common(): print(f'{v:4} {k}')
    for p in prem: print('PREM', p)
