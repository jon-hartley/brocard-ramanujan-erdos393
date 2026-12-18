module

public import BrocardErdos.Erdos393GapUpper

@[expose] public section

/-!
# `a! b! = c!` has only finitely many nontrivial solutions

The two-factorial case of Erdős Problem #373, from the bound `n − f(n) ≤ 3 log₂ n`
(Theorem J(b), `Erdos393GapUpper.gap_le_three_log2`).

If `2 ≤ a ≤ b ≤ c − 2` and `a! b! = c!`, put `k = c − b`. Then `a! = (b+1)⋯(b+k)` is a window
of width `k − 1`, so `f(a) ≤ k − 1`. Since every factor exceeds `a`, `k < a` and
`2^k ≤ a^(a−k)`. With `a − k ≤ 3 log₂ a` this bounds `a`, hence `b < a!` and `c < b + a`.
-/

open Real Filter Finset
open WindowFinal Erdos393Limit

namespace FactProd

lemma window_prod (b k : ℕ) : (b + k).factorial = b.factorial * ∏ i ∈ range k, (b + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, show b + (k + 1) = (b + k) + 1 by ring,
      Nat.factorial_succ]
    ring

lemma prod_two_mul (k : ℕ) : ∏ i ∈ range k, (2 * (i + 1)) = 2 ^ k * k.factorial := by
  rw [prod_mul_distrib, prod_const, card_range, prod_range_add_one_eq_factorial]

lemma prod_add_two (k : ℕ) : ∏ i ∈ range k, (i + 2) = (k + 1).factorial := by
  rw [← prod_range_add_one_eq_factorial, prod_range_succ']
  simp

/-- The elementary part: a solution with `k = c − b ≥ 2` has `f(a) ≤ k − 1`, `k < a`
and `2^k ≤ a^(a−k)`. -/
theorem key {a b k : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hk : 2 ≤ k)
    (h : a.factorial * b.factorial = (b + k).factorial) :
    f a ≤ k - 1 ∧ k < a ∧ 2 ^ k ≤ a ^ (a - k) := by
  have hP : ∏ i ∈ range k, (b + 1 + i) = a.factorial := by
    have := window_prod b k
    rw [← h, mul_comm] at this
    exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b) this).symm
  -- the window
  have hw : IsWindow a (k - 1) := by
    refine ⟨(range k).image (fun i => b + 1 + i), b + 1, by omega, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy), card_range]; exact hk
    · intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
      rw [mem_range] at hi; omega
    · rw [prod_image (fun x _ y _ hxy => by simpa using hxy)]; exact hP
  have hf : f a ≤ k - 1 := Nat.sInf_le hw
  -- k < a
  have hka : k < a := by
    by_contra hc; push Not at hc
    have h1 : ∏ i ∈ range k, (i + 2) ≤ ∏ i ∈ range k, (b + 1 + i) :=
      prod_le_prod' (fun i _ => by omega)
    rw [prod_add_two, hP] at h1
    have h3 : (a + 1).factorial ≤ (k + 1).factorial := Nat.factorial_le (by omega)
    have h4 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
    have h5 := Nat.factorial_pos a
    have h6 : (a + 1) * a.factorial ≤ a.factorial := by rw [← h4]; exact h3.trans h1
    nlinarith
  -- 2^k k! ≤ a! ≤ k! a^(a−k)
  have hlow : 2 ^ k * k.factorial ≤ a.factorial := by
    rw [← prod_two_mul, ← hP]
    exact prod_le_prod' (fun i hi => by rw [mem_range] at hi; omega)
  have hup : a.factorial ≤ k.factorial * a ^ (a - k) := by
    have hsplit := window_prod k (a - k)
    rw [show k + (a - k) = a by omega] at hsplit
    rw [hsplit]
    apply Nat.mul_le_mul_left
    calc ∏ i ∈ range (a - k), (k + 1 + i) ≤ ∏ _i ∈ range (a - k), a :=
          prod_le_prod' (fun i hi => by rw [mem_range] at hi; omega)
      _ = a ^ (a - k) := by rw [prod_const, card_range]
  have h2k : 2 ^ k ≤ a ^ (a - k) := by
    have := le_trans hlow hup
    rw [mul_comm] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos k)
  exact ⟨hf, hka, h2k⟩

set_option maxHeartbeats 4000000 in
/-- Every nontrivial solution of `a! b! = c!` has `a < A` for an absolute constant `A`. -/
theorem a_bounded : ∃ A : ℕ, ∀ a b c : ℕ, 2 ≤ a → a ≤ b → b + 2 ≤ c →
    a.factorial * b.factorial = c.factorial → a < A := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  obtain ⟨N, hN⟩ := Erdos393GapUpper.gap_le_three_log2
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp
    (((ev_logsq (1/40) (by norm_num)).and (ev_log (1/40) (by norm_num))).and (ev_loggt 1))
  refine ⟨max (max N N2) 3, fun a b c ha hab hbc h => ?_⟩
  by_contra hA; push Not at hA
  have haN : N ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have haN2 : N2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  obtain ⟨⟨E1, E2⟩, E3⟩ := hN2 a haN2
  set k := c - b with hk
  have hc : c = b + k := by omega
  rw [hc] at h
  obtain ⟨hf, hka, h2k⟩ := key ha hab (by omega) h
  have hgap := hN a haN
  set L := log (a:ℝ) with hL
  have hlogb : Real.logb 2 a = L / log 2 := rfl
  rw [hlogb] at hgap
  have haR : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hfk : (f a : ℝ) ≤ k - 1 := by
    have : f a + 1 ≤ k := by omega
    have : (f a : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  -- a − k ≤ 3 L / log 2
  have hak : (a:ℝ) - k ≤ 3 * (L / log 2) := by linarith
  -- k log 2 ≤ (a − k) L
  have h2kR : (k:ℝ) * log 2 ≤ ((a - k : ℕ) : ℝ) * L := by
    have h1 : ((2:ℝ) ^ k) ≤ (a:ℝ) ^ (a - k) := by exact_mod_cast h2k
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_pow] at h2
  have hcast : ((a - k : ℕ) : ℝ) = a - k := by rw [Nat.cast_sub hka.le]
  rw [hcast] at h2kR
  have hL0 : 1 ≤ L := E3
  have hq : (0.69:ℝ) ≤ log 2 := by linarith
  -- (a − k) log 2 ≤ 3 L
  have hak2 : ((a:ℝ) - k) * log 2 ≤ 3 * L := by
    have hq0 : (0:ℝ) < log 2 := by linarith
    have e : 3 * (L / log 2) * log 2 = 3 * L := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hak hq0.le]
  -- so k (log 2)^2 ≤ 3 L^2, and a log 2 ≤ ...
  have hamk0 : (0:ℝ) ≤ a - k := by have : (k:ℝ) < a := by exact_mod_cast hka
                                   linarith
  have hk2 : (k:ℝ) * (log 2 * log 2) ≤ 3 * L * L := by nlinarith
  have hfinal : (a:ℝ) * (log 2 * log 2) ≤ 3 * L * L + 3 * L * log 2 := by nlinarith
  have E1' : L ^ 2 ≤ 1/40 * a := E1
  have E2' : L ≤ 1/40 * a := E2
  have hq2 : (0.4761:ℝ) ≤ log 2 * log 2 := by nlinarith
  have hapos : (0:ℝ) < a := by linarith
  have h1 : (a:ℝ) * 0.4761 ≤ a * (log 2 * log 2) := mul_le_mul_of_nonneg_left hq2 hapos.le
  have h2 : 3 * L * log 2 ≤ 3 * L * 0.7 := by nlinarith
  have h3 : 3 * L * L ≤ 3 * (1/40 * a) := by nlinarith
  linarith

/-- **The two-factorial case of Erdős Problem #373.** `a! b! = c!` has only finitely many
solutions with `2 ≤ a ≤ b ≤ c − 2`. -/
theorem finite : {p : ℕ × ℕ × ℕ | 2 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 + 2 ≤ p.2.2 ∧
    p.1.factorial * p.2.1.factorial = p.2.2.factorial}.Finite := by
  obtain ⟨A, hA⟩ := a_bounded
  refine ((range A ×ˢ range A.factorial ×ˢ range (A.factorial + A) : Finset _).finite_toSet).subset ?_
  intro p hp
  obtain ⟨a, b, c⟩ := p
  simp only [Set.mem_setOf_eq] at hp
  obtain ⟨ha, hab, hbc, h0⟩ := hp
  have haA := hA a b c ha hab hbc h0
  set k := c - b with hk
  have hc : c = b + k := by omega
  have h : a.factorial * b.factorial = (b + k).factorial := by rw [← hc]; exact h0
  obtain ⟨-, hka, -⟩ := key ha hab (by omega) h
  have hP : ∏ i ∈ range k, (b + 1 + i) = a.factorial := by
    have := window_prod b k
    rw [← h, mul_comm] at this
    exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b) this).symm
  have hb1 : b + 1 ≤ a.factorial := by
    rw [← hP]
    calc b + 1 = b + 1 + 0 := rfl
      _ ≤ ∏ i ∈ range k, (b + 1 + i) :=
        single_le_prod' (fun i _ => by omega) (show 0 ∈ range k by rw [mem_range]; omega)
  have hfa : a.factorial ≤ A.factorial := Nat.factorial_le haA.le
  simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
  omega

end FactProd

