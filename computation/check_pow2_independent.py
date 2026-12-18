"""Independent check of Proposition 8.9: for n = 2^r, is there a set S of >= 2 distinct
integers with product n! and max(S) - min(S) <= n - 3?   (Written separately from gap2check.py.)

Facts used (each proved in the paper):
  * Prop. 8.8: such S lies in [n+3, inf) and max(S) >= 2n.
  * min(S) <= (n!)^(1/t) <= max(S), t = |S|.
  * Lemma 8.5 (exact form): v2(n!) <= sum_{e>=1, 2^e <= max S} min(t, floor(m/2^e) + 1), m = max S - min S.
Methods (all different from the first program):
  * very high windows: n-smoothness of candidates by repeated gcd with the primorial;
  * low windows: numpy window sums of p-adic valuations over n-smooth integers;
  * exact step: a 0-1 integer program, solved by HiGHS, for the exponent equations.
"""
import sys, math, time
import numpy as np
import pulp

n = int(sys.argv[1]); M = n - 3
t0 = time.time()
# primes up to n, and v_p(n!)
sv = np.ones(n + 1, bool); sv[:2] = False
for i in range(2, int(n ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
P = [int(p) for p in np.nonzero(sv)[0]]
need = {}
for p in P:
    c, q = 0, n
    while q: q //= p; c += q
    need[p] = c
V2 = need[2]
assert V2 == n - 1, "n must be a power of 2"
NF = math.factorial(n)
LN = math.lgamma(n + 1)

def iroot(x, k):
    """floor of the k-th root of a positive integer x (Newton's method on integers)."""
    if x < 2: return x
    y = 1 << ((x.bit_length() + k - 1) // k)
    while True:
        z = ((k - 1) * y + x // y ** (k - 1)) // k
        if z >= y: break
        y = z
    while y ** k > x: y -= 1
    while (y + 1) ** k <= x: y += 1
    return y

def count_ok(t, top):
    s, e = 0, 1
    while (1 << e) <= top:
        s += min(t, (M >> e) + 1); e += 1
    return s >= V2


def count_ok_bits(t, E):
    """count condition with every level e <= E allowed (E an upper bound for floor(log2 top))."""
    return sum(min(t, (M >> e) + 1) for e in range(1, E + 1)) >= V2

high, low_top = [], 0
LOG2 = math.log(2)
for t in range(2, M + 2):
    lg = LN / t                                  # natural log of the mean
    if lg < math.log(n + 3) - 1e-9: continue     # Prop. 8.8: the mean is at least min(S) >= n+3
    if lg > 700:                                 # top = mean + M <= 2 * mean
        E = int(lg / LOG2) + 2
    else:
        top_up = math.exp(lg) * (1 + 1e-9) + 2 + M
        if top_up < 2 * n: continue              # Prop. 8.8: max(S) >= 2n
        E = int(math.log2(top_up)) + 1
    if not count_ok_bits(t, E): continue         # Lemma 8.5 (generous: E is an upper bound)
    if lg > math.log(10 ** 8):                  # mean above 1e8: very high window
        g = iroot(NF, t)                         # exact floor of the mean, only for survivors
        if g + 1 + M < 2 * n or g + 1 < n + 3: continue
        high.append((t, g))
    else:
        low_top = max(low_top, int(math.exp(lg) * (1 + 1e-9)) + 2 + M)
print(f"n={n}: very high windows possible for t = {[t for t, _ in high]}; low windows end by {low_top}", flush=True)

# --- very high windows: every factor is an n-smooth divisor of n! within M of the mean
primorial = 1
for p in P: primorial *= p
def smooth_divisor(x):
    y = x
    while True:
        d = math.gcd(y, primorial)
        if d == 1: break
        y //= d
    if y != 1: return False
    for p in P:                                  # exponents must fit inside n!
        e = 0
        while x % p == 0: x //= p; e += 1
        if e > need[p]: return False
    return True
high_found = []
def vec_small(x):
    out = {}
    for p in P:
        e = 0
        while x % p == 0: x //= p; e += 1
        if e: out[p] = e
    return out
for t, g in high:
    D = [x for x in range(max(1, g - M), g + M + 2) if smooth_divisor(x)]
    if len(D) < 2: continue
    print(f"  t={t}: {len(D)} smooth divisors near the mean; solving exactly", flush=True)
    vd = {x: vec_small(x) for x in D}
    for i in range(len(D)):
        sub = [x for x in D if D[i] <= x <= D[i] + M]
        if len(sub) < 2: continue
        prob = pulp.LpProblem("high", pulp.LpMinimize)
        y = {x: prob.add_variable(f"y{x}", cat="Binary") for x in sub}
        prob += 0
        for p in P:
            prob += (pulp.lpSum(vd[x][p] * y[x] for x in sub if p in vd[x]) == need[p])
        prob += y[D[i]] == 1
        st = prob.solve(pulp.HiGHS(msg=False)).status.name
        if st == "Optimal":
            S = [x for x in sub if y[x].value() > 0.5]
            assert math.prod(S) == NF
            high_found.append((min(S), max(S), len(S)))
        elif st != "Infeasible":
            high_found.append(("UNRESOLVED", t, D[i]))
print(f"  very high windows: {high_found if high_found else 'none'}", flush=True)

# --- low windows: b in [2n, low_top], window [a0, b] with a0 = max(n+3, b-M)
T = low_top
isp = np.ones(T + 1, bool); isp[:2] = False         # primes up to T
for i in range(2, int(T ** 0.5) + 1):
    if isp[i]: isp[i * i::i] = False
smooth = np.ones(T + 1, bool); smooth[:2] = False   # n-smooth: no prime factor above n
for p in np.nonzero(isp)[0]:
    if p > n: smooth[p::p] = False
b = np.arange(2 * n, T + 1); b = b[smooth[b]]
a0 = np.maximum(n + 3, b - M)
for p in P:
    if len(b) == 0: break
    if len(b) > 2000:
        v = np.zeros(T + 1, np.int32); q = p
        while q <= T:
            v[q::q] += 1; q *= p
        v[~smooth] = 0
        cs = np.concatenate(([0], np.cumsum(v)))
        ok = (cs[b + 1] - cs[a0]) >= need[p]
    else:
        ok = np.empty(len(b), bool)
        for i, (bb, aa) in enumerate(zip(b.tolist(), a0.tolist())):
            s = 0
            for x in range(((aa + p - 1) // p) * p, bb + 1, p):
                if smooth[x]:
                    y = x
                    while y % p == 0: y //= p; s += 1
            ok[i] = s >= need[p]
    b, a0 = b[ok], a0[ok]
print(f"  low window tops passing every prime: {len(b)}", flush=True)

# --- exact step: 0-1 program  sum_{x in S} v_p(x) = v_p(n!) for every p <= n
def vec(x):
    out = {}
    for p in P:
        if p > x: break
        e = 0
        while x % p == 0: x //= p; e += 1
        if e: out[p] = e
    return out
found = []
for bb, aa in zip(b.tolist(), a0.tolist()):
    xs = [x for x in range(aa, bb + 1) if smooth[x]]
    prob = pulp.LpProblem("window", pulp.LpMinimize)
    y = {x: prob.add_variable(f"y{x}", cat="Binary") for x in xs}
    prob += 0
    vecs = {x: vec(x) for x in xs}
    for p in P:
        terms = [vecs[x][p] * y[x] for x in xs if p in vecs[x]]
        prob += (pulp.lpSum(terms) == need[p])
    prob += pulp.lpSum(y.values()) >= 2
    st = prob.solve(pulp.HiGHS(msg=False)).status.name
    if st == "Optimal":
        S = [x for x in xs if y[x].value() > 0.5]
        assert math.prod(S) == NF
        found.append((min(S), max(S), len(S)))
    elif st != "Infeasible":
        found.append(("UNRESOLVED", aa, bb, st))
    print(f"    window [{aa},{bb}]: {st}", flush=True)
found = high_found + found
print(f"n={n}: windows of width <= n-3: {found if found else 'NONE'}   ({time.time()-t0:.0f}s)")
