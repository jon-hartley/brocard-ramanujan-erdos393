import numpy as np
from math import lgamma, log
D=[0,388,476,204,172,80,36,42,48,54,60,66]
Dl=lambda k: D[k]/300 if k<12 else 0.0
print("net gain per unit log p at multiplicity j: (19/150)j - Delta(j)")
for j in range(1,13): print(j, round(19/150*j-Dl(j),3))
N=10**6
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
lg=np.zeros(N+1); lg[s]=np.log(np.nonzero(s)[0]); th=np.cumsum(lg)
n=np.arange(200,N+1)
S=sum(Dl(j)*(th[n//j]-th[n//(j+1)]) for j in range(1,12))
LF=np.array([lgamma(x+1) for x in n])
# Dabrowski square case: n!/(4a^2)=u(u+1); worst-case extra cost 1.587*log(2a) + loss 38/150*log(2a)
for a in [1,2,3,10,100,1000,10**6]:
    L=log(2*a)
    marg=19/150*(2*LF-2*2*L)-10-S-1.587*L   # log(X(X-1)) ~ 2 log u ~ log n! - 2log(2a)... use log(n!/(4a^2))
    marg=19/150*(LF-2*L)-10-S-(476/300)*L
    print("a=",a,"last failure n =",n[marg<=0].max(),"margin at 1e6:",round(marg[-1]))
# P(n!+1): theta(P) >= theta(n) + (300/476)*(38/150*logn! -10 - S)
lb=th[n]+(300/476)*(38/150*LF-10-S)
for x in [10**3,10**4,10**5,10**6]:
    i=x-200; print("n=",x," theta(P(n!+1)) >=",round(lb[i]),"  ratio to n:",round(lb[i]/x/1.01624,2), " /(n log n):",round(lb[i]/x/log(x)/1.01624,3))
print("first n with bound P>n:", n[lb/1.01624>n].min())
