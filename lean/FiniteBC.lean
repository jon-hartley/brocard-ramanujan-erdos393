import ScanBData.All
import ScanCData.All

/-!
# The finite ranges of Theorems B and C

Below the endpoints of `EndpointBC` the equations are ruled out by kernel computation:
a direct search for very small `n`, and the modular scans `ScanB.finite` (`8 ≤ n < 10^6`)
and `ScanC.finite` (`7 ≤ n < 50000`) above that.
-/

namespace FiniteBC

/-- All solutions of `n! = x(x+1)` with `n < 8` (then `x ≤ 70`). -/
theorem smallB : ∀ n : Fin 8, ∀ x : Fin 71,
    n.val.factorial = x.val * (x.val + 1) → n.val = 2 ∨ n.val = 3 := by
  decide +kernel

/-- All solutions of `n! = x(x+1)(x+2)` with `n < 7` (then `x ≤ 8`). -/
theorem smallC : ∀ n : Fin 7, ∀ x : Fin 9,
    n.val.factorial = x.val * (x.val + 1) * (x.val + 2) →
      n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 := by
  decide +kernel

theorem finiteB {n x : ℕ} (hn : n < 1000000) (he : n.factorial = x * (x+1)) :
    n = 2 ∨ n = 3 := by
  rcases Nat.lt_or_ge n 8 with h8 | h8
  · have hfac : n.factorial ≤ (7 : ℕ).factorial := Nat.factorial_le (by omega)
    have h7 : (7 : ℕ).factorial = 5040 := by decide
    have hx : x < 71 := by
      by_contra hx
      have : 71 * 72 ≤ x * (x + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact smallB ⟨n, h8⟩ ⟨x, hx⟩ he
  · exact absurd he (ScanB.finite n h8 hn x)

theorem finiteC {n x : ℕ} (hn : n < 50000) (he : n.factorial = x * (x+1) * (x+2)) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
  rcases Nat.lt_or_ge n 7 with h7 | h7
  · have hfac : n.factorial ≤ (6 : ℕ).factorial := Nat.factorial_le (by omega)
    have h6 : (6 : ℕ).factorial = 720 := by decide
    have hx : x < 9 := by
      by_contra hx
      have : 9 * 10 * 11 ≤ x * (x + 1) * (x + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega
    exact smallC ⟨n, h7⟩ ⟨x, hx⟩ he
  · exact absurd he (ScanC.finite n h7 hn x)

#print axioms ScanB.finite
#print axioms ScanC.finite
#print axioms FiniteBC.finiteB
#print axioms FiniteBC.finiteC

end FiniteBC
