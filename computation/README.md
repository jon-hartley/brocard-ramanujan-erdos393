# Computations

These scripts produce the numerical claims of the paper that are not machine-checked in Lean.
Python 3 with `numpy`, `scipy` and `gmpy2`; C files compile with `gcc -O2`.

| File | Paper | What it does |
| --- | --- | --- |
| `fn2.py`, `runlist.py` | Figure 1 | Exact `f(n)`: for each width `m` and number of factors `t`, tries every start `a` with `a ≤ (n!)^(1/t) ≤ a + m`, then searches for the intermediate factors, pruning by prime exponents. `python3 runlist.py 2 200 1`. |
| `f393_values.csv` | Figure 1 | Output for `n ≤ 200`: `f(n)`, `n − f(n)`, an optimal window. Agrees with OEIS A388302 for `n ≤ 79`. |
| `gap2check.py`, `low3.c` (or `low2.c`), `exact.py` | Prop. 8.9 (powers of 2) | Decides whether `n = 2^r` has a window of width `≤ n − 3`, using `b ≥ 2n` (Prop. 8.8, Lean `Pow2Window.pow2_window`), the exact even-factor count, a divisor test for very high windows, the smooth-divisibility filter `low3.c` for low windows (`low2.c` is a simpler version with the same output), and an exhaustive complement search `exact.py`. Build `gcc -O2 -o low3 low3.c`, then `python3 gap2check.py 512`. Finds `[35, 64]` for `n = 32`; finds nothing for `n = 16, 64, 128, …, 16384` (`n = 16384` takes about 5 minutes). |
| `check_pow2_independent.py` | Prop. 8.9 (independent check) | A second program for the same decision, written separately: smoothness of very-high candidates by repeated gcd with the primorial, low windows by numpy window sums, and the exact step as a 0-1 integer program solved by HiGHS (`pip install pulp highspy`). `python3 check_pow2_independent.py 16384` takes about 20 minutes. It agrees with `gap2check.py` for every `n = 2^r`, `4 ≤ r ≤ 14`, including the window `[35, 64]` for `n = 32`. |
| `a.py`, `c.py` | Prop. 4.2, Theorems K and L | Chebyshev-sum margins and cutoffs (7,981; 26,053; Theorem K's 8,040; Theorem L's lower bounds). |
| `pair.py`, `lvl4.py` | Theorem G, widths 3–4 | Cutoffs for the one-pair, two-pair and square configurations. |
| `lvl5.py`, `lvl5cut.py`, `lvl5cuts.json` | Theorem G, width 5 | Reduction of the 16 width-5 shapes by residue class mod 60, and their cutoffs. |
| `f3b.py`, `f5b.py` | Theorem G | Three-term (Prop. 8.1) cutoffs, including 1,869,618,073 for the hard class of `{0,2,5}`. |
| `shapes.c`, `sieve3.c`, `sieve5.c` | Theorem G | Residue sieves below the cutoffs. |
| `lin.py` | Theorem H | Explicit thresholds such as `f(n) > n/100` for `n ≥ 10^13`. |
| `b.py`, `dab.c` | Theorem K | Finite check of `n! + a² = y²` for `a ≤ 10^4`: 310 solutions. |
