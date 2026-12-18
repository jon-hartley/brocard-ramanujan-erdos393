from math import lgamma, log
def legendre(n,p):
    s=0;q=p
    while q<=n: s+=n//q; q*=p
    return s
def margin(n):
    M=lgamma(n+1)
    E23=legendre(n,2)*log(2)+legendre(n,3)*log(3)
    th=(1+2e-8)*n                       # BKLNW upper bound
    x=n/2; th2=x*(1-0.2/log(x)**2)      # Dusart lower bound, x>=3594641
    loss=0.928*(th-log(6))+0.536*(th-th2)
    lhs=0.464*(2*M/3-E23)
    rhs=(2/3)*(M/3+log(3)+log(6))+2*2.333+6*log(6)+loss+0.464*2*log(6)
    return lhs-rhs
lo,hi=10**9,3*10**9
while hi-lo>1:
    mid=(lo+hi)//2
    if margin(mid)>0: hi=mid
    else: lo=mid
print("first n with margin>0:",hi, " margin there",margin(hi))
for n in [hi, 2*10**9, 10**10, 10**12, 10**15]: print(n, round(margin(n)), round(margin(n)/n,4))
