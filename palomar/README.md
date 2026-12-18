# Lean proofs: factorials near squares and products of nearby integers

Lean 4 formalization for J. S. Hartley, *Resolving Brocard–Ramanujan and Erdős 393: factorials near
squares and products of nearby integers* (paper in `../paper/`). It is laid out as a
[Palomar](https://palomar-registry.org/) submission:

| File | Role |
| --- | --- |
| `Challenge.lean` | The statements a reader audits. Mathlib-only imports; each proof is `sorry`. |
| `Solution.lean` | The same statements, each closed by a theorem of the library. |
| `comparator.json` | The declarations `lake comparator` checks, and the permitted axioms. |
| `formalization.yaml` | Provenance, authorship, scope and AI disclosure. |
| `BrocardErdos/` | The proof development. |
| `OAI/` | The part of OpenAI's `openai/math` (revision `d8a83e95`, Apache-2.0) that the proofs import, ported to this toolchain; the changed lines are listed in `OAI/PATCHES.md`. |

## Main results (`Challenge.lean`)

| Paper | Lean name (namespace `BrocardErdos`) |
| --- | --- |
| Theorem A (Brocard–Ramanujan) | `brocard_ramanujan` |
| Theorem B | `factorial_eq_two_consecutive` |
| Theorem C | `factorial_eq_three_consecutive` |
| Theorem D (#393) | `spread_one`, `spread_two` |
| Corollary E | `factorial_mul_factorial_near` |
| Theorem F (#393, `f(n) → ∞`) | `spread_eventually_false` |
| Theorem I (#393, `f(n)/n → 1`) | `f393_div_tendsto_one` |
| Theorem J (#393, the gap `n − f(n)`) | `f393_le_of_dvd`, `f393_gap_unbounded`, `f393_gap_upper` |
| Theorem K (Dąbrowski) | `dabrowski_log`, `dabrowski_le` |
| Theorem L (#977) | `large_prime_factorial_add_one`, `large_prime_factorial_sub_one` |
| Proposition 8.3 | `two_adic_window` |
| Proposition 8.8 | `pow2_window` |
| Corollary 8.7 (#373, two factorials) | `factorial_mul_factorial_finite` |

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`
outside `Challenge.lean` and no `native_decide`.

## How the proofs work

* **Height bound for a pair** (`PairHeight.lean`). OpenAI's global inequality `Cyclic.Global`,
  proved from `Spectral.inequality`, applied to `(√J + √A)/(√J − √A)` for coprime `A + 1 = J`
  with the hexagonal shape at `q = 4`. `Height3.lean` extends it to coprime triples `u + d = v`.
* **Theorems A–C for large `n`** (`FactorPairs.lean`, `EndpointBC.lean`, `TheoremA.lean`). Both
  orientations of the pair bound for `(x, x+1)` (B), `(x(x+2), (x+1)²)` (C) and `(u, u+1)` with
  `4u(u+1) = n!` (A), against `log n! ≥ n log n − n` and Mathlib's primorial and binomial bounds,
  fail for `n ≥ 10^6` (A, B) and `n ≥ 50,000` (C).
* **Finite ranges** (`Scan*.lean`, `Scan*Data/`). Kernel-checked scans carry `n! mod M` from one
  `n` to the next, `M` a product of 32 primes, reading one hint per `n`:
    * A and B (`8 ≤ n < 10^6`): a prime `p` and `w ≢ 0` with `w² ≡ g·(n! + 1)` (A) or
      `w² ≡ g·(4n! + 1)` (B) mod `p`, where `g` is a non-residue certified once by Euler's
      criterion;
    * C (`7 ≤ n < 50,000`): a Bézout identity `u·(z^p − z) + v·(z³ − z − n!) = 1` in `F_p[z]`.
  `gen_scan.py` writes the hint files; they are data the kernel checks, not trusted code.
* **Erdős #393** (`Erdos393*.lean`, `FnInfinity.lean`, `Window*.lean`, `RadSum.lean`,
  `TwoAdic.lean`, `GapLemmas.lean`, `Pow2Window.lean`), **Dąbrowski** (`Dabrowski.lean`),
  **#977** (`Erdos977.lean`) and **a!b! = c!** (`CorollaryE.lean`, `FactProd.lean`) follow the
  paper, with the simplifications noted in its Appendix A.

## Build and check

Lean `v4.35.0-rc2` (see `lean-toolchain`) and Mathlib `0653561` (see `lakefile.toml`).

```sh
lake exe cache get
lake build                       # the library, Challenge and Solution
python3 gen_scan.py A BrocardErdos/ScanAData   # optional: regenerate a certificate
bash scripts/verify-comparator.sh  # Palomar's check: Lean kernel plus nanoda and con-ron
```

A full build takes about an hour on two cores; each certificate part needs up to 3 GB of memory.

## Credits

The height inequality is OpenAI's (`openai/math`, Apache-2.0); the files in `OAI/` are theirs,
with the toolchain changes in `OAI/PATCHES.md`. Berish, Hotta and Tariolle gave the first proofs of
Brocard–Ramanujan from the same inequality; no code from Tariolle's Lean proof is used here. The
Lean code was written with Anthropic's Claude (Claude Opus 5.5) under the author's direction.
