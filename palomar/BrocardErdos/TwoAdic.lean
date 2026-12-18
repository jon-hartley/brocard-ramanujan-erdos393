module

public import Mathlib

@[expose] public section

/-!
# Proposition 8.3: the 2-adic window bound

If `n!` is a product of distinct integers in `[a, b]` with `a ≥ 1`, then
`n ≤ (b - a) + log₂ b + 2 + s₂(n)`, where `s₂(n)` is the binary digit sum of `n`.
Equivalently `b - a ≥ n - s₂(n) - log₂ b - 2`.
Proof: the product of all of `[a, b]` is `b!/(a-1)!`, and `n!` divides it.
-/

open Finset Nat

namespace TwoAdic

lemma digitSum_le_log (m : ℕ) : (Nat.digits 2 m).sum ≤ Nat.log 2 m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hle : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length • 1 :=
    List.sum_le_length_nsmul _ 1 (fun x hx => Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx))
  rw [Nat.length_digits 2 m (by norm_num) hm.ne'] at hle
  simpa using hle

lemma val_factorial (m : ℕ) : padicValNat 2 (m !) + (Nat.digits 2 m).sum = m := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ m
  have hs : (Nat.digits 2 m).sum ≤ m := Nat.digit_sum_le 2 m
  simp only [show (2:ℕ) - 1 = 1 from rfl, one_mul] at h
  omega

theorem two_adic_window {n a b : ℕ} (S : Finset ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hprod : ∏ x ∈ S, x = n !) :
    n ≤ (b - a) + Nat.log 2 b + 2 + (Nat.digits 2 n).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set I := Ico a (b + 1) with hI
  have hsub : S ⊆ I := fun x hx => by
    rw [hI, Finset.mem_Ico]; have := hS x hx; omega
  have hdvd : n ! ∣ ∏ x ∈ I, x := hprod ▸ Finset.prod_dvd_prod_of_subset S I id hsub
  have hIpos : (∏ x ∈ I, x) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro x hx; rw [hI, Finset.mem_Ico] at hx; omega
  have hsplit : (a - 1)! * ∏ x ∈ I, x = b ! := by
    have h1 := Finset.prod_Ico_consecutive (fun x : ℕ => x) (show 1 ≤ a from ha) (show a ≤ b + 1 by omega)
    rw [← prod_Ico_id_eq_factorial b, ← h1]
    congr 1
    have := prod_Ico_id_eq_factorial (a - 1)
    rw [Nat.sub_add_cancel ha] at this
    exact this.symm
  have hv1 : padicValNat 2 (n !) ≤ padicValNat 2 (∏ x ∈ I, x) :=
    (padicValNat_dvd_iff_le hIpos).mp ((pow_padicValNat_dvd).trans hdvd)
  have hv2 : padicValNat 2 ((a - 1)!) + padicValNat 2 (∏ x ∈ I, x) = padicValNat 2 (b !) := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) hIpos, hsplit]
  have e1 := val_factorial n
  have e2 := val_factorial b
  have e3 := val_factorial (a - 1)
  have d3 := digitSum_le_log (a - 1)
  have hl : Nat.log 2 (a - 1) ≤ Nat.log 2 b := Nat.log_mono_right (by omega)
  omega

end TwoAdic
