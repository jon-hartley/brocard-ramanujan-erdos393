# Lean proofs: Theorems B, C, D, F, Corollary E, Propositions 6–7, f(n)/n → 1, n − f(n) unbounded but O(log n) (Erdős #393), and asymptotic forms of Theorems K (Dąbrowski) and L (Erdős #977)

Companion to *Resolving Brocard–Ramanujan and Erdős 393: Factorials near squares and products of nearby integers* (J. S. Hartley, December 2026).
These files build on OpenAI's Lean formalization of Beal's conjecture. All code here is our own. For Theorem A the build uses Tariolle's Lean proof of Brocard–Ramanujan, which is not included: the build script fetches it from his repository, and our files only import his modules: `FactorPairs` uses his public `height_of_global`, `brocard_global`, `gain`, `rate` and `contribution`; `Height3` also calls lemmas from his `LowJets` and `HeightBridge` through `import all`; Theorem A is his own `Erdos398Pure.lean`.

| Theorem | Lean name | File | Statement |
| --- | --- | --- | --- |
| A | `erdos_398` | Tariolle's `Erdos398Pure.lean` | `(∃ m, n ! + 1 = m^2) ↔ n = 4 ∨ n = 5 ∨ n = 7` |
| B | `erdos_xx1`, `erdos_xx1_set` | `TheoremsBC.lean` | `{n \| ∃ x, n ! = x*(x+1)} = {2, 3}` |
| C | `factorial_three_consecutive`, `…_set` | `TheoremsBC.lean` | `{n \| ∃ x, n ! = x*(x+1)*(x+2)} = {3, 4, 5, 6}` |
| D (#393) | `spread_one`, `spread_two`, `f_ge_three` | `Erdos393.lean` | `f(n) = 1` iff `n ∈ {2,3}`; `f(n) ≤ 2` iff `2 ≤ n ≤ 7`; `f(n) ≥ 3` for `n ≥ 8` |
| E | `corollaryE` | `CorollaryE.lean` | `a! b! = c!`, `a ≤ b ≤ c−2`, `c−b ≤ 4` ⇒ `(a,b,c) = (6,7,10)` |
| F (#393) | `erdos393_tendsto` | `FnInfinity.lean` | `∀ K, ∃ N, ∀ n ≥ N, ¬ SpreadProduct n! K`, i.e. `f(n) → ∞` |
| Prop. 8.1 | `height3` | `Height3.lean` | height bound for any coprime triple `u + d = v` |
| Prop. 8.3 | `TwoAdic.two_adic_window` | `TwoAdic.lean` | if `n!` is a product of distinct integers in `[a, b]`, `1 ≤ a ≤ b`, then `n ≤ (b − a) + ⌊log₂ b⌋ + 2 + s₂(n)` (Mathlib only) |
| J(a) (#393) | `Erdos393Gap.f_le_of_dvd`, `Erdos393Gap.gap_unbounded` | `Erdos393Gap.lean` | if `n + 1 = k!·r`, `k ≥ 3`, `r = 1 ∨ k+1 ≤ r`, then `f n ≤ n − k`; and `∀ C, ∃ n, f n + C < n` (so `f(n) = n − O(1)` is false) |
| J(b) (#393) | `Erdos393GapUpper.gap_upper`, `gap_le_three_log2` | `Erdos393GapUpper.lean` | `∀ δ > 0, ∃ N, ∀ n ≥ N, (n:ℝ) ≤ f n + (2 + δ) * logb 2 n`; with `δ = 1`, `n ≤ f n + 3 log₂ n` eventually |
| (for J(b)) | `Erdos393GapUpper.no_high` | `Erdos393GapUpper.lean` | for large `n`, a window `[a, a+K]` for `n!` with `K + 1 ≤ n` ends below `2^(⌊εn/2⌋+1)` (the high-window case of `window_ratio`, from `height3`) |
| (for J(b)) | `GapLemmas.kummer_window` | `GapLemmas.lean` | `d + 1 + (b − a) = n` ⇒ `d! ∣ choose b n` ⇒ `d ≤ log₂ b + s₂(d)` (Mathlib + TwoAdic) |
| (for J(b)) | `GapLemmas.count_bound` | `GapLemmas.lean` | `n ≤ #S + (b − a)/2 + log₂ b + 3 + s₂(n)` (even factors counted separately; Mathlib + TwoAdic) |
| K (Dąbrowski) | `Dabrowski.dab_log'`, `Dabrowski.dab_n_le_a'` | `Dabrowski.lean` | for large `n`, `n! + a² = y²`, `1 ≤ a` ⇒ `log n! ≤ 18 log a` (so `n! ≤ a^18`), hence `n ≤ a`; from `pair_bound` applied to `n! = (y−a)(y+a)` |
| L (#977) | `Erdos977.large_prime_plus'`, `large_prime_minus'` | `Erdos977.lean` | for large `n`, `n! + 1` and `n! − 1` each have a prime factor `p ≥ 0.12·n·log n`; from `pair_bound` on `(n!, n!+1)` and `(n!−1, n!)` |
| Prop. 8.8 (#393, `n = 2^r`) | `Pow2Window.pow2_window` | `Pow2Window.lean` | if `(2^r)!` is a product of distinct integers in `[a, b]` with `b − a + 3 ≤ 2^r`, then `2·2^r ≤ b` and `2^r + 3 ≤ a` (Kummer via Mathlib's `padicValNat_choose`; Mathlib + `GapLemmas`) |
| Cor. 8.7 (#373, two factorials) | `FactProd.finite` | `FactProd.lean` | `{(a, b, c) | 2 ≤ a ∧ a ≤ b ∧ b + 2 ≤ c ∧ a! * b! = c!}` is finite; from `gap_le_three_log2` |
| I (#393), limit | `Erdos393Limit.f_div_tendsto_one` | `Erdos393Limit.lean` | `Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 1)`, where `f n = sInf {K \| ∃ S a, 1 ≤ a ∧ 2 ≤ #S ∧ S ⊆ [a, a+K] ∧ ∏ S = n!}` |
| (for I) | `WindowFinal.window_ratio` | `WindowFinal.lean` | `∀ ε > 0, ∃ N, ∀ n ≥ N`, every window `[a, a+K]` with `a ≥ 1` holding ≥ 2 distinct factors with product `n!` has `(1 − ε)·n ≤ K` |
| (for I) | `WindowCore.high_core` | `WindowCore.lean` | chain-pair summation of `pair_bound` over a high window (`K ≤ a`) |
| (for I) | `RadSum.rad_sum_bound` | `RadSum.lean` | `∑_{x∈S} log rad x ≤ n·log 4·(2 + log #S)` for distinct `S ⊆ [a, a+K]`, `K < n`, `∏ S = n!` (Mathlib only) |
| (for I) | `WindowPair.pair_bound` | `WindowPair.lean` | `pair_refined` for two elements `x < y` of a window, after removing their gcd |
| (for H) | `MertensBound.sum_log_div_le` | `Mertens.lean` | `∑_{p≤n} log p / p ≤ log n + log 4` (Mathlib only) |
| (for H, I) | `PairRefined.pair_refined` | `PairRefined.lean` | refined two-orientation pair bound: `0.464·log(uv) − … − 1.464·log rad(uv) − (4/3)·log rad(d) ≤ 2(max(log v/3, 10) + 2.333)`, from `height3` |

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `axioms.txt`). There is no `sorry` and no `native_decide`.

## How the proofs work

* **Large n.** `FactorPairs.lean` proves a two-orientation bound for any consecutive coprime pair `(u, v)` whose primes are at most `n` and whose simple primes divide `n!` once (`Costs`). Theorem B uses `(x, x+1)`. Theorem C uses `(x(x+2), (x+1)^2)`, with product `n!·(x+1)`. The only deep input is Tariolle's public `height_of_global`, applied to `brocard_global`, which is OpenAI's `Spectral.inequality`. At each prime the two local gains are compared with a charge against `primorial n` and `C(n, ⌊n/2⌋)·(n+1)`; `PrimeSumMono.lean` turns the pointwise comparison into one between prime sums. `EndpointBC.lean` gives the numerical contradiction for `n ≥ 10^6` (B) and `n ≥ 50,000` (C), from `log n! ≥ n log n − n` and Mathlib's primorial and binomial bounds.
* **Finite n.** One scan per theorem carries `n! mod M` from one `n` to the next, where `M` is a product of 32 primes, and reads a hint for each `n` from a packed tape.
    * B (8 ≤ n < 10^6, `ScanB.lean`): for each prime `p` a fixed non-residue `g` is certified once by Euler's criterion (`g^((p−1)/2) ≡ −1`). For each `n` the hint gives `p` and `w ≢ 0` with `w² ≡ g·(4·n! + 1) (mod p)`. Then `4·n! + 1` is a non-residue mod `p`, so it is not a square; but `n! = x(x+1)` would make it `(2x+1)²`.
    * C (7 ≤ n < 50,000, `ScanC.lean`): the hint gives a prime `p` and polynomials `u`, `v` with `u·(z^p − z) + v·(z³ − z − n!) = 1` in `F_p[z]`, where `z^p` is computed modulo the cubic by the kernel. A root `z = x + 1` would make the left side vanish.
    * `ScanCore.lean` proves the scan sound (and the primality and Euler tests); each part of `ScanBData/` and `ScanCData/` is a `decide +kernel` check over plain `Nat` definitions with no Mathlib in scope. `gen_scan.py` writes the hints; they are not trusted.
* **Proposition 8.1** (`Height3.lean`) extends the consecutive-pair height bound from `X + 1 = Y` to any coprime triple. At primes not dividing the third term, the local analysis for consecutive pairs applies unchanged. At primes dividing it, OpenAI's peeling lemma and the inactive clause apply; at `p = 2` with `v₂ = 1`, a direct ultrametric argument is used. The primes 2 and 3 are charged a flat −3.
* **Theorem F** (`FnInfinity.lean`) applies Proposition 8.1 in both orientations to the two ends `u < v` of a window. This bounds `log v` by `19–23·n + O_K(1)`, which contradicts `n! ≤ v^(K+1)` for large `n`.
* **f(n)/n → 1** (`Erdos393Limit.lean`; Theorem I of the paper). Fix `ε > 0`, and let `S ⊆ [a, a+K]` be a window for `n!` with `K < (1−ε)n`. Split at `2^m`, where `m = ⌊εn/2⌋`. *Low window* (`a + K < 2^(m+1)`): `two_adic_window` gives `n ≤ K + m + 3 + log₂ n`, so `K ≥ (1−ε)n` for large `n`. *High window*: `a ≥ 2^m`, so `t = #S ≤ log n! / log a ≤ (6/ε)·log n`, and every `y/gcd(x,y)` exceeds `2^44`. Apply `pair_bound` to each chain pair `(s_i, s_{i+1})`; each element lies in at most two pairs. `high_core` sums these into `0.1306·log n! ≤ O(t·log n) + O(n) + 2.928·n·log 4·(2 + log t)`, with the radicals bounded by `rad_sum_bound` (via `θ(n/j) ≤ (n/j)·log 4` and the harmonic sum). Since `t = O(log n)`, the right side is `O(n log log n)`, and `final_contra` gives a contradiction for large `n`. This proves the limit; the paper's exponent `1 − c₁` is not formalized.
* **Theorem D** reduces a window of width 1 or 2 to the four shapes `{a,a+1}`, `{a+1,a+2}`, `{a,a+2}` and `{a,a+1,a+2}`. These are Theorems B, A and C.

## Reproduce

Pins:
* Lean 4.34.1;
* `openai/math` at `d8a83e95f2784780115951f4e26343f0de305676`;
* Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` with its cache;
* `Tariolle/brocard-ramanujan`, verified with checkout `8b32ea8` (Lean sources as at `72a35d0`).

Run:

```sh
OAI_LEAN=… MATHLIB=… TARIOLLE=… ./lean/build_bc.sh
```

The script regenerates all certificate data, so the generators are not trusted. Building OpenAI's library took 32 minutes on two cores. The Theorem B scan (40 parts) takes about 20 minutes and the Theorem C scan (20 parts) about 8; each part needs about 3 GB of memory, so they are compiled one at a time. Tariolle's regenerated certificate matched his published SHA-256 hashes.

On 17 December 2026 `build_bc.sh` was run end to end from a clean copy of this supplement, at the pins above, after the Theorem B and C code was rewritten (new `FactorPairs`, `EndpointBC`, `PrimeSumMono`, scans and `FiniteBC`, and a restructured end of `Height3`). It completed with no errors and no `sorry`, and `AxAll.lean` printed only `propext`, `Classical.choice` and `Quot.sound` for all 18 headline theorems, including `ScanB.finite` and `ScanC.finite`. The build has not been rechecked with `leanchecker`.

## Relation to the paper

The formal proofs use the consecutive-pair height bound `height_of_global` and its local weights (cutoffs 10^6 and 50,000), not the paper's Proposition 2.1 and Lemmas 3.1 and 4.1 (cutoff 7,981). Those lemmas are formalized separately, with Proposition 2.1 as a hypothesis.

`TwoAdic.lean`, `Mertens.lean` and `RadSum.lean` need only Mathlib; `GapLemmas.lean` needs Mathlib and `TwoAdic`. `PairRefined`, `WindowPair`, `WindowCore`, `WindowFinal`, `Erdos393Limit`, `Erdos393Gap`, `Erdos393GapUpper`, `Dabrowski` and `Erdos977` were compiled on 17 December 2026 in the replay build directory against `Height3` and `BrocardBound`, with the pins above; axiom output is in `axioms.txt`.

Formalized from the paper's Sections 8–9: Proposition 8.1, Theorem F, Proposition 8.3, the limit statement of Theorem I, Theorem J(a) (`n − f(n)` is unbounded), Theorem J(b) in the form `n − f(n) ≤ (2 + δ) log₂ n` for every `δ > 0` and large `n`, Theorem K in the form `n! ≤ a^18` (hence `n ≤ a`) for large `n`, Theorem L with constant 0.12 for large `n`, Proposition 8.8 (windows for `(2^r)!`), and Corollary 8.7 (`a! b! = c!` has finitely many nontrivial solutions). Not formalized: the sharper form `2 log₂ n + log₂ log₂ n + 1` of Theorem J(b) and the bound `b < n²/7`, the explicit constant 0.0892 and the bound for `n ≥ 10^13` in Theorem H, the error term `O(n^{1−c₁} log n)` in Theorem I, Theorem G (levels three to five; its finite ranges were checked by residue sieves outside Lean), the explicit threshold `max(8040, 6a)` and the count of 310 solutions in Theorem K, the constant 0.159 and the threshold 80,599 in Theorem L, the exact values of `f(n)` for `n ≤ 200`, and Proposition 8.9 (`f(2^r) = 2^r − 2` for `r = 4` and `6 ≤ r ≤ 14`). The programs behind these computations are in `computation/` (see its README).
