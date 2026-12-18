# For each width-5 shape (offsets subset of {0..5} containing 0,5) and each residue class a mod 60,
# find best Lemma-2 configuration: disjoint pairs (i,j) that become consecutive after dividing by gcd=j-i,
# forced when (a+i) ≡ 0 mod (j-i)  [then gcd(a+i,a+j) = j-i  iff ((a+i)/(j-i)) and ((a+j)/(j-i)) consecutive: always consecutive]
# or square tricks {i-1,i,i+1}. Mass fraction = (#elements used)/t (square triple counts 4 units of t... use log mass: pair = 2/t, square triple = 4/t)
from itertools import combinations
import math
L=60
shapes=[]
for mask in range(16):
    mid=[k for k in range(1,5) if mask>>(k-1)&1]
    shapes.append([0]+mid+[5])
def configs(S, r):
    t=len(S); best=0.0; bestc=None
    pairs=[]
    for i,j in combinations(S,2):
        d=j-i
        if (r+i)%d==0: pairs.append(((i,j),2))
    sq=[((i-1,i,i+1),4) for i in S if i-1 in S and i+1 in S]
    items=pairs+sq
    # choose disjoint subset maximizing mass
    for k in range(len(items)+1):
        for comb in combinations(items,k):
            used=[x for c,_ in comb for x in c]
            if len(used)!=len(set(used)): continue
            m=sum(w for _,w in comb)/t
            if m>best: best=m; bestc=comb
    return best,bestc
def feasible(S,r,n=50):
    # residue class r mod 60 must allow each prime 2,3,5 to divide some factor (n large)
    for q in (2,3,5):
        if not any((r+i)%q==0 for i in S): return False
    return True
worst={}
for S in shapes:
    w=10; wc=None
    for r in range(L):
        if not feasible(S,r): continue
        m,c=configs(S,r)
        if m<w: w=m; wc=(r,c)
    worst[tuple(S)]=(w,wc)
    cut=math.exp(1+8.04/w) if w>0 else float('inf')
    print(S, "worst mass", round(w,3), "class",wc[0] if wc else None, "-> cutoff ~", f"{cut:.3g}")
