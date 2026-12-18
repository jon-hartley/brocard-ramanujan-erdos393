# Resolving Brocard–Ramanujan and Erdős 393

Paper, Lean 4 proofs and computations for

> Jonathan S. Hartley, *Resolving Brocard–Ramanujan and Erdős 393: factorials near squares and products of nearby integers* (December 2026).

The paper uses the height inequality proved in Lean in OpenAI's formalization of Beal's conjecture (`openai/math`, revision `d8a83e95`) to settle three equations:
- `n! = x(x+1)` holds only for `n = 2, 3`;
- `n! = x(x+1)(x+2)` holds only for `n = 3, 4, 5, 6`;
- for Erdős Problem 393, the least width `f(n)` of a window of integers whose product is `n!` satisfies `f(n) → ∞`, `f(n)/n → 1`, and `n − f(n)` is unbounded but `O(log n)`.

| Folder | Contents |
| --- | --- |
| `paper/` | LaTeX source and PDF |
| `lean/` | Lean 4 proofs, the build script, and the certificate generator; see `lean/README.md` for the theorem-by-theorem list |
| `computation/` | Programs behind the numerical claims that are not machine-checked; see `computation/README.md` |

## Building the Lean proofs

The proofs build on OpenAI's development and on Tariolle's Lean proof of Brocard–Ramanujan ([Tariolle/brocard-ramanujan](https://github.com/Tariolle/brocard-ramanujan)). Neither is included here; the build script fetches nothing itself, so check them out at the pins listed in `lean/README.md` and run

```sh
OAI_LEAN=/path/to/openai-math/lean MATHLIB=/path/to/mathlib4 TARIOLLE=/path/to/brocard-ramanujan ./lean/build_bc.sh
```

The script rebuilds OpenAI's library through Tariolle's replay, regenerates every certificate, compiles all modules, and ends by printing the axioms of each headline theorem. On two cores it takes under two hours and needs about 4 GB of memory.

## Licence

Code (`lean/`, `computation/`): Apache License 2.0, see `LICENSE`. Paper (`paper/`): CC BY 4.0, see `paper/LICENSE`.
