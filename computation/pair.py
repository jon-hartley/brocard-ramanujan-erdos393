import numpy as np
from math import lgamma, log
D=[0,388,476,204,172,80,36,42,48,54,60,66]
Dl=lambda k: D[k]/300 if k<12 else 0.0
N=5*10**7
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
lg=np.zeros(N+1); lg[s]=np.log(np.nonzero(s)[0]); th=np.cumsum(lg); del lg,s
n=np.arange(200,N+1,dtype=np.int64)
S=np.zeros(len(n))
for j in range(1,12): S+=Dl(j)*(th[n//j]-th[n//(j+1)])
from scipy.special import gammaln
LF=gammaln(n+1.0)
def report(name,frac,extra):
    marg=19/150*(frac*LF-1)-10-S-extra
    bad=n[marg<=0]; print(name,"last failure",bad.max(),"margin/n at 5e7",round(marg[-1]/N,4))
report("eq a(a+1)(a+3) / a(a+2)(a+3): pair mass 2/3", 2/3, 476/300*log(6))
report("eq a(a+3): n!/9 = b(b+1)", 1.0, 476/300*log(3)+19/150*log(9))
# tail check at n=5e7 with Dusart lower / BKLNW upper bounds
x=N; Sb=sum(Dl(j)*((1+2e-8)*x/j-(x/(j+1))*(1-0.2/log(x/(j+1))**2)) for j in range(1,12))
LFx=lgamma(x+1); print("tail bound S/n at 5e7:",round(Sb/x,5)," exact S/n:",round(S[-1]/x,5),
 " margin with bound:",round(19/150*((2/3)*LFx-1)-10-Sb-476/300*log(6)))
