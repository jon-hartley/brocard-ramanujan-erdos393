import math, sys
sys.setrecursionlimit(10000)
n=int(sys.argv[1]) if len(sys.argv)>1 else 512
P=[p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
idx={p:i for i,p in enumerate(P)}
def vec(x):
    v=[0]*len(P)
    for i,p in enumerate(P):
        while x%p==0: x//=p; v[i]+=1
    return v if x==1 else None
vn=[0]*len(P)
for i,p in enumerate(P):
    q=n
    while q: q//=p; vn[i]+=q
def search(a,b,limit=2_000_000):
    els=[(x,vec(x)) for x in range(a,b+1)]
    els=[(x,v) for x,v in els if v is not None]
    need=[sum(v[i] for _,v in els)-vn[i] for i in range(len(P))]
    if min(need)<0: return "fails divisibility"
    calls=[0]
    def rec(need, used, last_for):
        calls[0]+=1
        if calls[0]>limit: raise RuntimeError("limit")
        k=max((i for i in range(len(P)) if need[i]>0), default=-1)
        if k<0: return []
        p=P[k]
        start=last_for.get(k,-1)+1
        for j in range(start,len(els)):
            x,v=els[j]
            if j in used or v[k]==0: continue
            if any(v[i]>need[i] for i in range(len(P)) if v[i]): continue
            # x must not contain a larger prime with need 0 (already covered by the check above)
            nd=need[:]
            for i in range(len(P)):
                if v[i]: nd[i]-=v[i]
            lf=dict(last_for); lf[k]=j
            r=rec(nd, used|{j}, lf)
            if r is not None: return [x]+r
        return None
    R=rec(need, frozenset(), {})
    if R is None: return "no window (exhaustive, %d nodes)"%calls[0]
    S=[x for x,_ in els if x not in set(R)]
    assert math.prod(S)==math.factorial(n)
    return "WINDOW FOUND: [%d,%d], %d factors"%(min(S),max(S),len(S))
for line in open('low_cands.txt'):
    b,amax,w=map(int,line.split())
    for a in range(max(515,b-509), amax+1):
        print(a,b,b-a, search(a,b), flush=True)
