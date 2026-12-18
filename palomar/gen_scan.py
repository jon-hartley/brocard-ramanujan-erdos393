"""Generate the kernel certificates for the finite ranges of Theorems B and C.

The data are untrusted: Lean's kernel re-runs every step of every scan.
Usage: python3 gen_scan.py B OUTDIR   (8 <= n < 10^6, Euler-criterion hints)
       python3 gen_scan.py C OUTDIR   (7 <= n < 50000, Bezout hints)
"""
import re
import math, sys
sys.set_int_max_str_digits(0)
from pathlib import Path

# steps per kernel-checked part (each C step does a cubic powering, so C parts are shorter)
PART = {"A": 10000, "B": 25000, "C": 2500}

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))

def write_parts(kind, out, lo0, hi, M, hints_for, fmt_hint):
    out = Path(out); out.mkdir(parents=True, exist_ok=True)
    F = math.factorial(lo0) % M
    names, lo, k = [], lo0, 0
    checkpoints = [(lo0, F)]
    while lo < hi:
        n_hi = min(hi, lo + PART[kind])
        hints = []
        for n in range(lo, n_hi):
            hints.append(hints_for(n, F))
            F = F * (n + 1) % M
        name = f"Part{k:02d}"
        W = 85 if kind == "C" else 25
        tape = 0
        for h in reversed(hints):
            tape = (tape << W) | h
        (out / f"{name}.lean").write_text(
            f"module\n\npublic import BrocardErdos.Scan{kind}Defs\n\nnamespace Scan{kind}\n\n"
            f"public theorem part{k:02d} : ScanCore.runT M {W} ok{kind} {n_hi - lo} {lo} {checkpoints[-1][1]}\n"
            f"    {tape} = some {F} := by\n"
            f"  decide +kernel\n\nend Scan{kind}\n")
        checkpoints.append((n_hi, F)); names.append(name)
        lo, k = n_hi, k + 1
    # chaining file
    lines = ["module", "", f"public import BrocardErdos.Scan{kind}"]
    lines += [f"public import BrocardErdos.Scan{kind}Data.{nm}" for nm in names]
    lines += ["", "@[expose] public section", "", f"namespace Scan{kind}", "",
              f"theorem base : {checkpoints[0][1]} = ({lo0} : ℕ).factorial % M := by decide +kernel", ""]
    concl = {"A": "∀ m, i.factorial + 1 ≠ m ^ 2", "B": "∀ x, i.factorial ≠ x * (x + 1)",
             "C": "∀ x, i.factorial ≠ x * (x + 1) * (x + 2)"}[kind]
    lines += [f"theorem finite : ∀ i, {lo0} ≤ i → i < {hi} → {concl} := by"]
    prev = "base"
    for j in range(len(names)):
        lines.append(f"  have s{j:02d} := step (n' := {checkpoints[j + 1][0] if j + 1 < len(checkpoints) else hi}) part{j:02d} {prev} (by norm_num)")
        prev = f"s{j:02d}.1"
    lines.append("  intro i h1 h2")
    for j in range(len(names) - 1):
        nxt = checkpoints[j + 1][0]
        lines.append(f"  rcases Nat.lt_or_ge i {nxt} with h | h{j:02d}")
        lines.append(f"  · exact s{j:02d}.2 i ({'h1' if j == 0 else f'h{j-1:02d}'}) h")
    last = len(names) - 1
    lines.append(f"  exact s{last:02d}.2 i ({'h1' if last == 0 else f'h{last-1:02d}'}) h2")
    lines += ["", f"end Scan{kind}", ""]
    (out / "All.lean").write_text("\n".join(lines))
    return names

def sqrt_mod(a, p):
    """Tonelli-Shanks square root of a quadratic residue a modulo an odd prime p."""
    a %= p
    if a == 0: return 0
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r

def lean_list(path, name):
    """Read `def <name> : List Nat := [...]` from a Lean file next to this script."""
    text = (Path(__file__).resolve().parent / "BrocardErdos" / path).read_text()
    m = re.search(r"def " + name + r" : List Nat := \[([0-9,]*)\]", text)
    return [int(x) for x in m.group(1).split(",")]

def gen_B(out):
    ps = lean_list("ScanBDefs.lean", "primes")
    gs = lean_list("ScanBDefs.lean", "nonres")
    M = math.prod(ps)
    def hint(n, F):
        for i, (p, g) in enumerate(zip(ps, gs)):
            a = g * ((4 * (F % p) + 1) % p) % p
            if a and pow(a, (p - 1) // 2, p) == 1:      # g*(4n!+1) is a nonzero square
                w = sqrt_mod(a, p)
                assert w and w * w % p == a
                return i + 32 * w
        raise SystemExit(f"no prime works at n = {n}")
    return write_parts("B", out, 8, 1000000, M, hint, str)

def gen_A(out):
    """Theorem A: n! + 1 is a non-residue modulo one of the Theorem B primes."""
    ps = lean_list("ScanBDefs.lean", "primes")
    gs = lean_list("ScanBDefs.lean", "nonres")
    M = math.prod(ps)
    def hint(n, F):
        for i, (p, g) in enumerate(zip(ps, gs)):
            a = g * ((F % p + 1) % p) % p
            if a and pow(a, (p - 1) // 2, p) == 1:
                w = sqrt_mod(a, p)
                assert w and w * w % p == a
                return i + 32 * w
        raise SystemExit(f"no prime works at n = {n}")
    return write_parts("A", out, 8, 1000000, M, hint, str)

# ---- Theorem C: polynomials over F_p as coefficient lists, lowest degree first ----
def _norm(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a

def _sub(a, b, p):
    n = max(len(a), len(b))
    return _norm([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])

def _mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return _norm(out)

def _divmod(a, b, p):
    a, q = a[:], [0] * max(1, len(a) - len(b) + 1)
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b) and a:
        k = len(a) - len(b)
        f = a[-1] * inv % p
        q[k] = f
        a = _sub(a, [0] * k + [f * c % p for c in b], p)
    return _norm(q), a

def _ext_gcd(a, b, p):
    """Return (g, s, t) with s*a + t*b = g, g monic."""
    r0, r1, s0, s1, t0, t1 = a, b, [1], [], [], [1]
    while r1:
        q, r = _divmod(r0, r1, p)
        r0, r1 = r1, r
        s0, s1 = s1, _sub(s0, _mul(q, s1, p), p)
        t0, t1 = t1, _sub(t0, _mul(q, t1, p), p)
    inv = pow(r0[-1], p - 2, p)
    sc = lambda f: _norm([c * inv % p for c in f])
    return sc(r0), sc(s0), sc(t0)

def _zpow(c, p):
    """z^p reduced modulo z^3 - z - c, as (t0, t1, t2)."""
    f = [(-c) % p, p - 1, 0, 1]
    res, base, e = [1], [0, 1], p
    while e:
        if e & 1:
            res = _divmod(_mul(res, base, p), f, p)[1]
        base = _divmod(_mul(base, base, p), f, p)[1]
        e >>= 1
    return (res + [0, 0, 0])[:3]

def gen_C(out):
    ps = lean_list("ScanCDefs.lean", "primes")
    M = math.prod(ps)
    def hint(n, F):
        for i, p in enumerate(ps):
            c = F % p
            t = _zpow(c, p)
            Q = _norm([t[0], (t[1] - 1) % p, t[2]])
            f = [(-c) % p, p - 1, 0, 1]
            g, s, tt = _ext_gcd(Q, f, p)
            if g == [1]:
                u = (s + [0, 0, 0])[:3]
                v = (tt + [0, 0])[:2]
                # the five equations checked by the kernel
                lhs = _sub(_mul(u, Q, p), [], p)
                tot = _norm([((_mul(u, Q, p) + [0]*5)[k] + (_mul(v, f, p) + [0]*5)[k]) % p for k in range(5)])
                assert tot == [1], (n, p)
                h = i
                for k, val in enumerate([u[0], u[1], u[2], v[0], v[1]]):
                    assert val < 65536
                    h |= val << (5 + 16 * k)
                return h
        raise SystemExit(f"no prime works at n = {n}")
    return write_parts("C", out, 7, 50000, M, hint, str)

if __name__ == "__main__":
    kind, out = sys.argv[1], sys.argv[2]
    names = {"A": gen_A, "B": gen_B, "C": gen_C}[kind](out)
    print(kind, len(names), "parts")
