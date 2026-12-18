import numpy as np, math
from scipy.special import gammaln
exec(open('lvl5.py').read().split("worst={}")[0])   # reuse shapes, configs, feasible
D=[0,388,476,204,172,80,36,42,48,54,60,66]
Dl=lambda k: D[k]/300 if k<12 else 0.0
D3=lambda j: max(Dl(j),Dl(2*j))
N=4*10**7
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
lg=np.zeros(N+1); lg[s]=np.log(np.nonzero(s)[0]); th=np.cumsum(lg); del lg,s
n=np.arange(300,N+1,dtype=np.int64)
S=sum(Dl(j)*(th[n//j]-th[n//(j+1)]) for j in range(1,12))
S3=sum(D3(j)*(th[n//j]-th[n//(j+1)]) for j in range(1,12))
LF=gammaln(n+1.0)
res={}
for Sh in shapes:
    t=len(Sh); worstcut=0; info=None
    for r in range(L):
        if not feasible(Sh,r): continue
        m,c=configs(Sh,r)
        if m==0: worstcut=float('inf'); info=('needs Prop 6',r); break
        rcount=len(c); sq=any(len(x)==3 for x,_ in c)
        loss=(S3 if sq else S)+rcount*(10+476/300*math.log(30))
        lhs=19/150*(m*LF-2*rcount*math.log(5)-rcount)
        marg=lhs-loss
        bad=n[marg<=0]; cut=int(bad.max()) if len(bad) else 300
        if marg[-1]<=0: cut=float('inf')
        if cut>worstcut: worstcut=cut; info=(r,c)
    res[tuple(Sh)]=worstcut
    print(Sh, "cutoff", worstcut, info if worstcut==float('inf') else "")
import json; json.dump({str(k):v for k,v in res.items() if v!=float('inf')}, open('lvl5cuts.json','w'))
