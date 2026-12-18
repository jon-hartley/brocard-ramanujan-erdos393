from math import log, lgamma
# Contradiction for window width K (all t) iff LHS > RHS, using Prop 6 per pair (adjacent pairing), bounds:
#  theta(x)<=(1+2e-8)x ; theta(n)-theta(n/2) <= 0.51n (n large) ; sum_{p<=K} log p/p < log K ; E23 <= 1.2431 n
def margin(n,K):
    M=lgamma(n+1)
    th=(1+2e-8)*n
    Pmax=(K+2)/2
    # max over P<=Pmax of 1.5946*P*log(K/P)+15.42*P  (<= at P=Pmax for the linear term, K/e for log term)
    plog=max(1.5946*min(K/2.718281828,Pmax)*log(K/min(K/2.718281828,Pmax)),0)
    rhs=0.464*1.2431*n + 0.928*th + 0.536*0.51*n + 1.464*th + 1.464*(K*log(K)+2*(1+2e-8)*K) + plog + 15.42*Pmax + 0.01*Pmax
    lhs=0.13067*M
    return lhs-rhs
import math
for c in [1/100,1/50,1/20,1/15,0.08,0.085]:
    lo,hi=10,10**300
    # find smallest L=log n with margin>0 at K=c n  (margin/n increasing in log n)
    a,b=5.0,700.0
    for _ in range(200):
        m=(a+b)/2; n=math.exp(m)
        if margin(n,c*n)>0: b=m
        else: a=m
    print(f"c={c:.4f}: f(n)>c n for log n > {b:.2f}  (n > 10^{b/2.302585:.1f})")
print("asymptotic constant 0.13067/1.464 =",0.13067/1.464)
