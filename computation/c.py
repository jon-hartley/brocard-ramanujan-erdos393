import numpy as np
from math import lgamma, log
D=[0,388,476,204,172,80,36,42,48,54,60,66]
Dl=lambda k: D[k]/300 if k<12 else 0.0
N=10**6
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
lg=np.zeros(N+1); lg[s]=np.log(np.nonzero(s)[0]); th=np.cumsum(lg)
n=np.arange(200,N+1)
S=sum(Dl(j)*(th[n//j]-th[n//(j+1)]) for j in range(1,12))
LF=np.array([lgamma(x+1) for x in n])
# general a, worst case 2a = n/3
L=np.log(n/3.0)
marg=19/150*(LF-2*L)-10-S-(476/300)*L
print("worst-case a=n/6: last failure",n[marg<=0].max(),"min margin n>=8040:",marg[n>=8040].min().round(2))
# 977
lb=(th[n]+(300/476)*(38/150*LF-10-S))/1.01624
for c in [1,2]:
    bad=n[lb<=c*n]; print("P(n!+1)>%dn for all n in [%d,1e6]"%(c,bad.max()+1))
# F(k)/k thresholds for 936-type
F=lambda k:0.46*k-Dl(k)
print("F(k)/k:",[round(F(k)/k,3) for k in range(1,8)],"needed > 2/3-0.46 =",round(2/3-0.46,4))
