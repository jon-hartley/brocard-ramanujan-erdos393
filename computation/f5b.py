from math import lgamma, log
# hard class of {0,2,5}: a ≡ 3 mod 30; triple u=3a, d=2(a+5), v=5(a+2) pairwise coprime, u+d=v.
# gain on u v (p>=5) = 0.464*(log(a(a+2)) - E23 - log 15 + ...) ; allowance (2/3) log v, v = 5(a+2) <= 5((n!)^{1/3}+2)
def legendre(n,p):
    s=0;q=p
    while q<=n: s+=n//q; q*=p
    return s
def margin(n):
    M=lgamma(n+1)
    E23=legendre(n,2)*log(2)+legendre(n,3)*log(3)
    th=(1+2e-8)*n; x=n/2; th2=x*(1-0.2/log(x)**2)
    loss=0.928*(th-log(6))+0.536*(th-th2)
    lhs=0.464*(2*M/3 - E23 - 1)            # mass of a(a+2) >= 2M/3 - 1 (p>=5 part; 3a's extra 3 and 5's extra 5 only help)
    rhs=(2/3)*(M/3+log(5)+1) + 2*2.333 + 6*log(6) + loss + (4/3)*log(2)   # d=2(a+5): its primes>=5 cost via kappa: bounded by (4/3) per log p of rad(d) ... use worst: d's primes p>=5 all have v_p(d)=v_p(n!) >=1
    return lhs-rhs
