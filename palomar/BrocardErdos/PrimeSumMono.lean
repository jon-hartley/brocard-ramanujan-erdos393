module


public import OAI.NumberTheory.Beal.Cyclic.PrimeSum

/-! Monotonicity of weighted prime sums: a pointwise inequality between two functions on primes
gives the same inequality between their sums `∑ f(p) log p`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

theorem primeSum_le {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasPrimeSum f a) (hg : HasPrimeSum g b)
    (hfg : ∀ q : Nat.Primes, f q ≤ g q) : a ≤ b := by
  have hlog : ∀ q : Nat.Primes, 0 ≤ log (q.val : ℝ) := fun q =>
    log_nonneg (by exact_mod_cast q.property.one_le)
  have hmono : primeSum f ≤ primeSum g := by
    unfold primeSum
    exact finsum_le_finsum (hf.fin.mul_left _) (hg.fin.mul_left _)
      (fun q => mul_le_mul_of_nonneg_right (hfg q) (hlog q))
  calc a = primeSum f := hf.eq.symm
    _ ≤ primeSum g := hmono
    _ = b := hg.eq

end OAI.NumberTheory.Beal.Cyclic
