module


@[expose] public section
/-!
# Definitions for the kernel-checked factorial scans (no Mathlib)

`runT` walks `n = lo, lo+1, …`, carrying `F = n! mod M` and reading a `w`-bit hint per step from a tape;
`primeB` is trial division for `p < 2^21`; `powMod` is binary exponentiation modulo `p`.
Soundness is proved in `ScanCore.lean`.
-/

namespace ScanCore

/-- Trial division by every `d` with `d^2 ≤ p`, for `2 ≤ p < 2^21` (so `d < 1449`). -/
def primeB (p : Nat) : Bool :=
  2 ≤ p && p < 2 ^ 21 && (List.range' 2 1448).all (fun d => p < d * d || p % d != 0)

def runT (M w : Nat) (ok : Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, F, _ => some F
  | k + 1, n, F, tape =>
    if ok n F (tape % 2 ^ w) then runT M w ok k (n + 1) (F * (n + 1) % M) (tape >>> w) else none

def powMod (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % p
  | k + 1, b, e =>
    if e = 0 then 1 % p else
      let r := powMod p k (b * b % p) (e / 2)
      if e % 2 = 1 then r * b % p else r

end ScanCore
