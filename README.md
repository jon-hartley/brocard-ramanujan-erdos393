# Resolving Brocard–Ramanujan, Erdős 393, and Parts of Erdos 373 and Erdos 977 with Beal's Height Inequality

Paper, Lean 4 proofs and computations for

> Jonathan S. Hartley, *Resolving Brocard–Ramanujan and Erdős 393: factorials near squares and products of nearby integers* (December 2026).

The paper uses the height inequality proved in Lean in OpenAI's formalization of Beal's conjecture (`openai/math`, revision `d8a83e95`) to settle these equations:
- `n! + 1 = m²` holds only for `n = 4, 5, 7` (Brocard–Ramanujan, reproved here);
- `n! = x(x+1)` holds only for `n = 2, 3`;
- `n! = x(x+1)(x+2)` holds only for `n = 3, 4, 5, 6`;
- for Erdős Problem 393, the least width `f(n)` of a window of integers whose product is `n!` satisfies `f(n) → ∞`, `f(n)/n → 1`, and `n − f(n)` is unbounded but `O(log n)`.

| Folder | Contents |
| --- | --- |
| `paper/` | LaTeX source and PDF |
| `palomar/` | Lean 4 proofs (a Lake project); see `palomar/README.md` |
| `computation/` | Programs behind the numerical claims that are not machine-checked; see `computation/README.md` |

## Lean proofs

| Folder | Contents |
| --- | --- |
| `palomar/` | A self-contained Lake project (Lean `v4.35.0-rc2`, Mathlib `0653561`) in the layout of the [Palomar](https://palomar-registry.org/) registry. It bundles the part of OpenAI's development that the proofs use (Apache-2.0, `palomar/OAI/`, porting changes in `palomar/OAI/PATCHES.md`), proves Theorem A itself, and needs nothing else. `Challenge.lean` states the main results with Mathlib-only imports; `Solution.lean` proves them. See `palomar/README.md`. |
| branch `lean-4.34` | Earlier version (Lean 4.34.1, folder `lean/`), built by `lean/build_bc.sh` against checkouts of OpenAI's development and of Tariolle's Brocard–Ramanujan proof (used for Theorem A). Kept for reference; Palomar requires every Lean file on the submitted commit to use the module system, so it is not on `main`. |

```sh
cd palomar
lake exe cache get
lake build
```

## Licence

Code (`palomar/`, `computation/`): Apache License 2.0, see `LICENSE`. Paper (`paper/`): CC BY 4.0, see `paper/LICENSE`.
