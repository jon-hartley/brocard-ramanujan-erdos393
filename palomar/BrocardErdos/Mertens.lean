module

public import Mathlib

@[expose] public section

/-!
# A Mertens-type upper bound

`∑_{p ≤ n} log p / p ≤ log n + log 4` for `n ≥ 1`, from Legendre's formula,
`n! ≤ n^n` and `primorial n ≤ 4^n`.
-/

open Finset Real

namespace MertensBound

lemma legendre_ge (n p : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    n / p ≤ (n.factorial).factorization p := by
  have hlog : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  rw [Nat.factorization_factorial hp hlog]
  have h1 : (1:ℕ) ∈ Ico 1 (n + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

lemma div_cast_ge (n p : ℕ) (hp : 0 < p) : (n:ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod n p
  have hm := Nat.mod_lt n hp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  rw [sub_le_iff_le_add, div_le_iff₀ hpR]
  have : (n:ℝ) = p * ((n / p : ℕ):ℝ) + ((n % p : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hm' : ((n % p : ℕ) : ℝ) ≤ p := by exact_mod_cast hm.le
  nlinarith

lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial) = ∑ p ∈ Nat.primesBelow (n + 1),
      ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors (by simpa using hp)
    have hle : p ≤ n := (Nat.Prime.dvd_factorial hpp).mp hdvd
    simp [Nat.primesBelow, hpp]; omega
  · intro p _; simp

theorem sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  -- lower bound for log n!
  have hlow : ∑ p ∈ Nat.primesBelow (n + 1), ((n:ℝ) / p - 1) * Real.log p
      ≤ Real.log (n.factorial) := by
    rw [log_factorial_eq]
    apply Finset.sum_le_sum
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h1 := div_cast_ge n p hpp.pos
    have h2 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by
      exact_mod_cast legendre_ge n p hpp hn
    nlinarith
  -- upper bound for log n!
  have hup : Real.log (n.factorial) ≤ n * Real.log n := by
    have h := Nat.factorial_le_pow n
    have hpos : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc Real.log (n.factorial) ≤ Real.log ((n:ℝ) ^ n) :=
          Real.log_le_log hpos (by exact_mod_cast h)
      _ = n * Real.log n := by rw [Real.log_pow]
  -- theta bound
  have htheta : ∑ p ∈ Nat.primesBelow (n + 1), Real.log p ≤ n * Real.log 4 := by
    have hprim : (primorial n : ℝ) ≤ (4:ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
    have heq : Real.log (primorial n) = ∑ p ∈ Nat.primesBelow (n + 1), Real.log p := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod]
      · rfl
      · intro p hp; have := (Finset.mem_filter.mp hp).2; exact_mod_cast this.ne_zero
    have hpos : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
    rw [← heq]
    calc Real.log (primorial n) ≤ Real.log ((4:ℝ) ^ n) := Real.log_le_log hpos hprim
      _ = n * Real.log 4 := by rw [Real.log_pow]
  have hexp : ∑ p ∈ Nat.primesBelow (n + 1), ((n:ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p
        - ∑ p ∈ Nat.primesBelow (n + 1), Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p hp
    have hp0 : (p:ℝ) ≠ 0 := by
      have := (Nat.mem_primesBelow.mp hp).2.pos; positivity
    field_simp
  have key : (n:ℝ) * ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    nlinarith [hlow, hup, htheta, hexp]
  exact le_of_mul_le_mul_left key hnR

end MertensBound

