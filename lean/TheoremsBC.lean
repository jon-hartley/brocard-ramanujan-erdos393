import FactorPairs
import EndpointBC
import FiniteBC
import BrocardBound

/-!
# Theorems B and C

* `erdos_xx1`: `n! = x (x+1)` only for `n = 2, 3` (Erdős's question, the case f(n) = 1 of
  Erdős Problem #393).
* `factorial_three_consecutive`: `n! = x (x+1) (x+2)` only for `n = 3, 4, 5, 6`.

The only deep input is OpenAI's `Spectral.inequality`, through `brocard_global`.
-/

open Real OAI.NumberTheory.Beal.Cyclic.Brocard.Pairs

theorem erdos_xx1 {n x : ℕ} (he : n.factorial = x * (x+1)) : n = 2 ∨ n = 3 := by
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at he; exact absurd he (Nat.factorial_ne_zero n)
    · exact h
  by_cases hn : n < 1000000
  · exact FiniteBC.finiteB hn he
  · have hb := boundB brocard_global (by omega) hx he
    exact absurd hb (not_le.mpr (EndpointBC.endpointB (by omega) hx he))

theorem factorial_three_consecutive {n x : ℕ} (he : n.factorial = x * (x+1) * (x+2)) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at he; simp at he; exact absurd he (Nat.factorial_ne_zero n)
    · exact h
  by_cases hn : n < 50000
  · exact FiniteBC.finiteC hn he
  · have hb := boundC brocard_global (by omega) hx he
    exact absurd hb (not_le.mpr (EndpointBC.endpointC (by omega) hx he))

/-- Set form of Theorem B. -/
theorem erdos_xx1_set : {n : ℕ | ∃ x, n.factorial = x * (x+1)} = {2, 3} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, he⟩; exact erdos_xx1 he
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

/-- Set form of Theorem C. -/
theorem factorial_three_consecutive_set :
    {n : ℕ | ∃ x, n.factorial = x * (x+1) * (x+2)} = {3, 4, 5, 6} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, he⟩; exact factorial_three_consecutive he
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨8, by decide⟩

#print axioms erdos_xx1
#print axioms factorial_three_consecutive
#print axioms erdos_xx1_set
#print axioms factorial_three_consecutive_set
