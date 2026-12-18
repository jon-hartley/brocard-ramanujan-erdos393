# Decide whether n = 2^r has a window of width <= n-3 (i.e. whether f(n) < n-2).
import sys, math, itertools, subprocess
from gmpy2 import mpz, iroot
n=int(sys.argv[1]); assert n & (n-1) == 0
M=n-3; N=mpz(math.factorial(n)); v2=n-1
def count_ok(t,m,b):
    s=0; e=1
    while (1<<e)<=b:
        s+=min(t,(m>>e)+1); e+=1
    return s>=v2
low_top=0; high=[]
LN=math.lgamma(n+1)                         # ln n!
for t in range(2,M+2):
    lr=LN/t                                    # ln of the geometric mean
    if t > 40 and lr < 30:                     # low windows only need an upper bound
        R=int(math.exp(lr)*(1+1e-9))+1         # safe upper bound for the mean (relative error 1e-9)
    else:
        R=int(iroot(N,t)[0])                   # exact for the few very high windows
    bmax=R+1+M
    if bmax<2*n or R+1<n+3: continue            # Lucas: b >= 2n, a >= n+3
    if not count_ok(t,M,bmax): continue
    if t > 40: low_top=max(low_top,bmax)      # many factors: low window
    else: high.append((t,R))                    # few factors: very high window
found=[]
for t,R in high:
    D=[x for x in range(R-M,R+M+2) if x>0 and N%x==0]
    def dfs(Q,k,start,lo,chosen):
        # choose k more elements of D (increasing, index >= start, all <= lo+M) with product Q
        if k==0:
            if Q==1: found.append(tuple(chosen))
            return
        for i in range(start,len(D)):
            x=D[i]
            if chosen and x-lo>M: break
            if Q % x: continue
            dfs(Q//x,k-1,i+1,lo if chosen else x,chosen+[x])
    dfs(N,t,0,0,[])
    print("  t=%d: %d divisors of n! near the mean" % (t,len(D)), flush=True)
out=subprocess.run(["./low3",str(n),str(2*n),str(max(low_top,2*n)),str(n+3),str(M)],capture_output=True,text=True)
cands=[tuple(map(int,l.split())) for l in out.stdout.split("\n") if l.strip()]
sys.argv=['x',str(n)]
g={'__name__':'t'}; exec(open('exact.py').read().split("for line in open('low_cands.txt'):")[0],g)
res=[]
for b,amax,w in cands:
    for a in range(max(n+3,b-M),amax+1):
        r=g['search'](a,b); res.append((a,b,r))
        if r.startswith("WINDOW"): found.append((a,b,r))
print("n=%d: high t=%s; low tops <= %d; low candidates %d; exact checks %d; windows of width <= n-3: %s"
      %(n,[t for t,_ in high],low_top,len(cands),len(res),found if found else "NONE"))
