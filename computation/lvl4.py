import numpy as np
from math import log
from scipy.special import gammaln
D=[0,388,476,204,172,80,36,42,48,54,60,66]
Dl=lambda k: D[k]/300 if k<12 else 0.0
D3=lambda j: max(Dl(j),Dl(2*j))
N=3*10**6
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
lg=np.zeros(N+1); lg[s]=np.log(np.nonzero(s)[0]); th=np.cumsum(lg)
n=np.arange(200,N+1,dtype=np.int64)
S=sum(Dl(j)*(th[n//j]-th[n//(j+1)]) for j in range(1,12))
S3=sum(D3(j)*(th[n//j]-th[n//(j+1)]) for j in range(1,12))
LF=gammaln(n+1.0); E=476/300*log(6)
def cut(name,lhs,loss):
    r=(2 if "two pairs" in name else 1); m=lhs-10*r-loss-r*E
    print(f"{name:45s} last failure {n[m<=0].max():>8d}   margin/n at 3e6 {m[-1]/N:.3f}")
cut("{0,4}: b(b+1)=n!/16",            19/150*(LF-log(16)), S)
cut("{0,1,4},{0,3,4}: pair, mass 2/3", 19/150*(2/3*LF-1), S)
cut("{0,2,4}: pair in n!/8, mass 2/3", 19/150*(2/3*(LF-log(8))-1), S)
cut("{0,1,2,4},{0,2,3,4}: square trick",19/150*(LF-1), S3)
cut("{0,1,3,4}: two pairs",           19/150*(LF-2), S)
cut("{0..4}: two pairs, mass 4/5",    19/150*(4/5*LF-2), S)
