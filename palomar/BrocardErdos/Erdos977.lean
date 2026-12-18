module

public import BrocardErdos.Dabrowski

@[expose] public section

/-!
# Erdős Problem #977, factorial case: `P(n! ± 1) ≥ 0.12 n log n` for large `n`

`WindowPair.pair_bound` (from `height3`) applied to the coprime pairs `(n!, n! + 1)` and
`(n! − 1, n!)`: if every prime factor of `n! ± 1` were below `B`, the radical of the pair
would be at most `4^(n + B)`, which is too small once `B < 0.12 n log n`.
-/

open Real Filter Finset
open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard
open WindowFinal

namespace Erdos977
open BrocardErdos.PairHeight

lemma log_rad_le_of_le (x B : ℕ) (h : ∀ p ∈ x.primeFactors, p ≤ B) :
    log ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) ≤ B * log 4 := by
  rw [RadSum.log_radical_eq]
  refine le_trans ?_ (RadSum.theta_le B)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le (h p hp), Nat.prime_of_mem_primeFactors hp⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt.le)

lemma not_dvd_succ (n q : ℕ) (hq : 2 ≤ q) (hqn : q ≤ n) : ¬ q ∣ n.factorial + 1 := by
  intro h
  have h1 : q ∣ n.factorial := Nat.dvd_factorial (by omega) hqn
  have := (Nat.dvd_add_right h1).mp h
  have := Nat.le_of_dvd one_pos this; omega

lemma not_dvd_pred (n q : ℕ) (hq : 2 ≤ q) (hqn : q ≤ n) : ¬ q ∣ n.factorial - 1 := by
  intro h
  have h1 : q ∣ n.factorial := Nat.dvd_factorial (by omega) hqn
  have hpos := Nat.factorial_pos n
  have h2 : q ∣ n.factorial - (n.factorial - 1) := Nat.dvd_sub h1 h
  rw [show n.factorial - (n.factorial - 1) = 1 by omega] at h2
  have := Nat.le_of_dvd one_pos h2; omega

/-- Core inequality for a consecutive pair `(x, x + 1)` with `x (x+1) = n! · w`, `w` coprime to 6. -/
lemma core (hg : Global Shape.Local) (n x B : ℕ) (hx : 0 < x) (hbig : 30 ≤ log ((x + 1 : ℕ) : ℝ))
    (f2 : ((x * (x + 1)).factorization 2 : ℝ) ≤ n) (f3 : ((x * (x + 1)).factorization 3 : ℝ) ≤ n)
    (hr : log ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) +
      log ((UniqueFactorizationMonoid.radical (x + 1) : ℕ) : ℝ) ≤ (n + B) * log 4) :
    0.464 * (log (x:ℝ) + log ((x + 1 : ℕ) : ℝ)) - 0.464 * (n * 0.7 + n * 1.2) - 6 * 1.9
      - 1.464 * ((n + B) * log 4) ≤ (2/3) * log ((x + 1 : ℕ) : ℝ) + 4.666 := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have l3 : log (3:ℝ) < 1.2 := by
    have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have l6 : log (6:ℝ) < 1.9 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hgcd : Nat.gcd x (x + 1) = 1 := by simp
  have hbig' : 30 ≤ log (((x + 1) / Nat.gcd x (x + 1) : ℕ) : ℝ) := by
    rw [hgcd, Nat.div_one]; exact hbig
  have hpb := WindowPair.pair_bound hg hx (Nat.lt_succ_self x) hbig'
  have hsub : ((x + 1 - x : ℕ) : ℝ) = 1 := by
    rw [show x + 1 - x = 1 by omega]; norm_num
  rw [hsub, Real.log_one, mul_zero, sub_zero] at hpb
  have l30 : 0 ≤ log (3:ℝ) := Real.log_nonneg (by norm_num)
  have g2 : (0:ℝ) ≤ (x * (x + 1)).factorization 2 := by positivity
  have g3 : (0:ℝ) ≤ (x * (x + 1)).factorization 3 := by positivity
  have hfac : ((x * (x + 1)).factorization 2 : ℝ) * log 2 +
      ((x * (x + 1)).factorization 3 : ℝ) * log 3 ≤ n * 0.7 + n * 1.2 := by nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
theorem large_prime_plus (hg : Global Shape.Local) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ p ∣ n.factorial + 1 ∧ 0.12 * n * log n ≤ p := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have l4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev_loggt 400)
  refine ⟨max N 3, fun n hn => ?_⟩
  have hL := hN n (le_trans (le_max_left _ _) hn)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
  by_contra hcon
  push Not at hcon
  set B := ⌊0.12 * n * log n⌋₊ with hB
  have hBR : (B:ℝ) ≤ 0.12 * n * log n := Nat.floor_le (by positivity)
  set x := n.factorial with hx
  have hx0 : 0 < x := Nat.factorial_pos n
  -- prime factors of x + 1 are ≤ B
  have hpf : ∀ p ∈ (x + 1).primeFactors, p ≤ B := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have := hcon p hpp hpd
    exact Nat.le_floor this.le
  have hr2 := log_rad_le_of_le (x + 1) B hpf
  have hr1 := Dabrowski.log_rad_le n x (dvd_refl _)
  have hr : log ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) +
      log ((UniqueFactorizationMonoid.radical (x + 1) : ℕ) : ℝ) ≤ (n + B) * log 4 := by
    nlinarith
  have hfx : (x * (x + 1)).factorization = x.factorization + (x + 1).factorization :=
    Nat.factorization_mul hx0.ne' (by omega)
  have z2 : (x + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_succ n 2 le_rfl (by omega))
  have z3 : (x + 1).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_succ n 3 (by norm_num) hn3)
  have f2 : ((x * (x + 1)).factorization 2 : ℝ) ≤ n := by
    rw [hfx, Finsupp.add_apply, z2, add_zero]; exact Dabrowski.fact2_le n
  have f3 : ((x * (x + 1)).factorization 3 : ℝ) ≤ n := by
    rw [hfx, Finsupp.add_apply, z3, add_zero]; exact Dabrowski.fact3_le n
  set M := log (x:ℝ) with hM
  have hfl := log_fact_ge n
  have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
  have hMbig : 399 * (n:ℝ) ≤ M := by
    have : (n:ℝ) * 400 ≤ n * log n := mul_le_mul_of_nonneg_left hL (by linarith)
    linarith
  have hxR : (0:ℝ) < x := by exact_mod_cast hx0
  have hy1 : M ≤ log ((x + 1 : ℕ) : ℝ) := Real.log_le_log hxR (by push_cast; linarith)
  have hy2 : log ((x + 1 : ℕ) : ℝ) ≤ M + log 2 := by
    have h1 : ((x + 1 : ℕ) : ℝ) ≤ 2 * x := by
      push_cast; have : (1:ℝ) ≤ x := by exact_mod_cast hx0
      linarith
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hxR.ne'] at this; linarith
  have hbig : 30 ≤ log ((x + 1 : ℕ) : ℝ) := by linarith
  have hc := core hg n x B hx0 hbig f2 f3 hr
  rw [l4] at hc
  have hnL : (n:ℝ) * log n - n ≤ M := hfl
  have hBl : (B:ℝ) * log 2 ≤ 0.12 * n * log n * 0.6931471808 := by
    have : 0 ≤ (B:ℝ) := by positivity
    nlinarith
  have hnl2 : (n:ℝ) * log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left l2l.le (by linarith)
  have hnlog : (n:ℝ) * 400 ≤ n * log n := mul_le_mul_of_nonneg_left hL (by linarith)
  nlinarith

set_option maxHeartbeats 4000000 in
theorem large_prime_minus (hg : Global Shape.Local) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ p ∣ n.factorial - 1 ∧ 0.12 * n * log n ≤ p := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have l4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev_loggt 400)
  refine ⟨max N 3, fun n hn => ?_⟩
  have hL := hN n (le_trans (le_max_left _ _) hn)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
  by_contra hcon
  push Not at hcon
  set B := ⌊0.12 * n * log n⌋₊ with hB
  have hBR : (B:ℝ) ≤ 0.12 * n * log n := Nat.floor_le (by positivity)
  have hf6 : 6 ≤ n.factorial := by
    have := Nat.factorial_le hn3
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  set x := n.factorial - 1 with hx
  have hx0 : 0 < x := by omega
  have hx1 : x + 1 = n.factorial := by omega
  have hpf : ∀ p ∈ x.primeFactors, p ≤ B := by
    intro p hp
    exact Nat.le_floor (hcon p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
  have hr1 := log_rad_le_of_le x B hpf
  have hr2 := Dabrowski.log_rad_le n (x + 1) (by rw [hx1])
  have hr : log ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) +
      log ((UniqueFactorizationMonoid.radical (x + 1) : ℕ) : ℝ) ≤ (n + B) * log 4 := by
    nlinarith
  have hfx : (x * (x + 1)).factorization = x.factorization + (x + 1).factorization :=
    Nat.factorization_mul hx0.ne' (by omega)
  have z2 : x.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_pred n 2 le_rfl (by omega))
  have z3 : x.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_pred n 3 (by norm_num) hn3)
  have f2 : ((x * (x + 1)).factorization 2 : ℝ) ≤ n := by
    rw [hfx, Finsupp.add_apply, z2, zero_add, hx1]; exact Dabrowski.fact2_le n
  have f3 : ((x * (x + 1)).factorization 3 : ℝ) ≤ n := by
    rw [hfx, Finsupp.add_apply, z3, zero_add, hx1]; exact Dabrowski.fact3_le n
  set M := log (n.factorial : ℝ) with hM
  have hfl := log_fact_ge n
  have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
  have hMbig : 399 * (n:ℝ) ≤ M := by
    have : (n:ℝ) * 400 ≤ n * log n := mul_le_mul_of_nonneg_left hL (by linarith)
    linarith
  have hxR : (0:ℝ) < x := by exact_mod_cast hx0
  have hy : log ((x + 1 : ℕ) : ℝ) = M := by rw [hx1]
  have hx2 : M ≤ log (x:ℝ) + log 2 := by
    rw [← Real.log_mul hxR.ne' (by norm_num)]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    have : (n.factorial : ℝ) = x + 1 := by exact_mod_cast hx1.symm
    have : (1:ℝ) ≤ x := by exact_mod_cast hx0
    linarith
  have hbig : 30 ≤ log ((x + 1 : ℕ) : ℝ) := by linarith
  have hc := core hg n x B hx0 hbig f2 f3 hr
  rw [l4, hy] at hc
  have hnL : (n:ℝ) * log n - n ≤ M := hfl
  have hBl : (B:ℝ) * log 2 ≤ 0.12 * n * log n * 0.6931471808 := by
    have : 0 ≤ (B:ℝ) := by positivity
    nlinarith
  have hnl2 : (n:ℝ) * log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left l2l.le (by linarith)
  have hnlog : (n:ℝ) * 400 ≤ n * log n := mul_le_mul_of_nonneg_left hL (by linarith)
  nlinarith

theorem large_prime_plus' : ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ,
    p.Prime ∧ p ∣ n.factorial + 1 ∧ 0.12 * n * log n ≤ p := large_prime_plus beal_global

theorem large_prime_minus' : ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ,
    p.Prime ∧ p ∣ n.factorial - 1 ∧ 0.12 * n * log n ≤ p := large_prime_minus beal_global

end Erdos977

