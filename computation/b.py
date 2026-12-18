import numpy as np
from math import isqrt, factorial
N=8100; A=1000
def isprime(m):
    if m<2: return False
    i=2
    while i*i<=m:
        if m%i==0: return False
        i+=1
    return True
ps=[]; p=N+1
while len(ps)<60:
    if isprime(p): ps.append(p)
    p+=1
alive=np.ones((N+1,A+1),bool); alive[0,:]=False; alive[:,0]=False
a2=np.arange(A+1,dtype=np.int64)**2
for p in ps:
    qr=np.zeros(p,bool); qr[(np.arange(p,dtype=np.int64)**2)%p]=True
    f=np.ones(N+1,dtype=np.int64)
    for k in range(1,N+1): f[k]=f[k-1]*k%p
    alive &= qr[(f[:,None]+a2[None,:])%p]
sv=np.argwhere(alive)
print("survivors:",len(sv),"max n:",sv[:,0].max())
sols=[]
for n,a in sv:
    v=factorial(int(n))+int(a)**2; r=isqrt(v)
    if r*r==v: sols.append((int(n),int(a),r))
    else: print("unresolved survivor",n,a)
print("solutions:",len(sols))
from collections import defaultdict
byA=defaultdict(list)
for n,a,y in sols: byA[a].append(n)
print("a=1..12:",{a:byA[a] for a in range(1,13)})
print("max n in any solution:",max(s[0] for s in sols))
print("a with a solution n>=8:",sorted({(n,a) for n,a,y in sols if n>=8}))
