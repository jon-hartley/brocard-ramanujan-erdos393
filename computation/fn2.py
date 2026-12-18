import sys, time
from gmpy2 import mpz, iroot
from math import factorial, log
def primes_upto(n): return [p for p in range(2,n+1) if all(p%q for q in range(2,int(p**.5)+1))]
def vec(x,P):
    v=[]
    for p in P:
        e=0
        while x%p==0: x//=p; e+=1
        v.append(e)
    return tuple(v), x==1
def solve(n):
    N=mpz(factorial(n)); P=primes_upto(n); k=len(P)
    for m in range(1,n+1):
        cand=set()
        for t in range(2,m+2):
            R=int(iroot(N,t)[0])
            if R<1: break
            for a in range(max(1,R-m),R+1): cand.add(a)
        for a in sorted(cand):
            b=a+m
            if N%a or N%b: continue
            Q=N//(a*b)
            if Q==1: return m,[a,b]
            el=[]
            for c in range(b-1,a,-1):
                if Q%c==0:
                    v,ok=vec(c,P)
                    if ok: el.append((c,v))
            need=list(vec(Q,P)[0])
            L=len(el)
            # suffix capacities
            cap=[[0]*k for _ in range(L+1)]
            for i in range(L-1,-1,-1):
                cap[i]=[cap[i+1][j]+el[i][1][j] for j in range(k)]
            slog=[0.0]*(L+1)
            for i in range(L-1,-1,-1): slog[i]=slog[i+1]+log(el[i][0])
            fail=set()
            chosen=[]
            def dfs(i,need,lq):
                if lq<1e-9 and not any(need): return True
                if i==L: return False
                if lq>slog[i]+1e-9: return False
                ci=cap[i]
                for j in range(k):
                    if need[j]>ci[j]: return False
                key=(i,tuple(need))
                if key in fail: return False
                c,v=el[i]
                # include
                if all(v[j]<=need[j] for j in range(k)):
                    nn=[need[j]-v[j] for j in range(k)]
                    chosen.append(c)
                    if dfs(i+1,nn,lq-log(c)): return True
                    chosen.pop()
                if dfs(i+1,need,lq): return True
                fail.add(key); return False
            if dfs(0,need,log(int(Q))):
                return m, sorted([a,b]+chosen)
    return None
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for n in range(lo,hi+1):
        t0=time.time(); m,S=solve(n)
        print(n,m,round(m/n,3),len(S),S[0],S[-1],f"{time.time()-t0:.1f}s",flush=True)
