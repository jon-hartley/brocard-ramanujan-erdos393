module

public import BrocardErdos.Erdos393GapUpper

@[expose] public section

/-!
# Dąbrowski's equation `n! + a² = y²`, square case

`n! = (y − a)(y + a)` is a product of two factors `2a` apart. `WindowPair.pair_bound`
(from `height3`) applied to this pair shows that `a` must be enormous:
for large `n`, every solution has `n! ≤ a^18`, so in particular `n ≤ a`.
-/

open Real Filter Finset
open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard
open WindowFinal

namespace Dabrowski
open BrocardErdos.PairHeight

lemma log_rad_le (n x : ℕ) (hx : x ∣ n.factorial) :
    log ((UniqueFactorizationMonoid.radical x : ℕ) : ℝ) ≤ n * log 4 := by
  rw [RadSum.log_radical_eq]
  refine le_trans ?_ (RadSum.theta_le n)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n.factorial := (Nat.dvd_of_mem_primeFactors hp).trans hx
    rw [Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpp).mp hpd), hpp⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt.le)

lemma fact2_le (n : ℕ) : (n.factorial.factorization 2 : ℝ) ≤ n := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have := TwoAdic.val_factorial n
  exact_mod_cast (show padicValNat 2 n.factorial ≤ n by omega)

lemma fact3_le (n : ℕ) : (n.factorial.factorization 3 : ℝ) ≤ n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.factorization_def _ Nat.prime_three]
  have h := @sub_one_mul_padicValNat_factorial 3 _ n
  have hs : (Nat.digits 3 n).sum ≤ n := Nat.digit_sum_le 3 n
  exact_mod_cast (show padicValNat 3 n.factorial ≤ n by omega)

set_option maxHeartbeats 4000000 in
/-- **Dąbrowski's equation, square case.** For large `n`, `n! + a² = y²` with `a ≥ 1`
forces `log n! ≤ 18 log a`, i.e. `n! ≤ a^18`. -/
theorem dab_log (hg : Global Shape.Local) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a y : ℕ, 1 ≤ a → n.factorial + a ^ 2 = y ^ 2 →
      log (n.factorial : ℝ) ≤ 18 * log (a:ℝ) := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have l3 : log (3:ℝ) < 1.2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
    have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have l4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l6 : log (6:ℝ) < 1.9 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev_loggt 2000)
  refine ⟨max N 1, fun n hn a y ha hy => ?_⟩
  have hL := hN n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hfl := log_fact_ge n
  set M := log (n.factorial : ℝ) with hM
  have hM0 : 0 ≤ M := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
  by_contra hcon
  push Not at hcon
  set A := log (a:ℝ) with hA
  have hA0 : 0 ≤ A := Real.log_nonneg (by exact_mod_cast ha)
  -- the factorization n! = x (x + 2a)
  have hay : a < y := by
    by_contra h; push Not at h
    have := Nat.pow_le_pow_left h 2
    have := Nat.factorial_pos n; omega
  set x := y - a with hx
  have hyx : y = x + a := by omega
  rw [hyx] at hy
  have hfx : n.factorial = x * (x + 2 * a) := by nlinarith [hy]
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at hfx; simp at hfx; exact absurd hfx (Nat.factorial_ne_zero n)
    · exact h
  set z := x + 2 * a with hz
  have hxz : x < z := by omega
  have hxR : (0:ℝ) < x := by exact_mod_cast hx0
  have hzR : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hMxz : M = log (x:ℝ) + log (z:ℝ) := by
    rw [hM, hfx, Nat.cast_mul, Real.log_mul hxR.ne' hzR.ne']
  have hzx : (z:ℝ) - x = 2 * a := by
    have : (z:ℝ) = x + 2 * a := by rw [hz]; push_cast; ring
    linarith
  have hzsub : ((z - x : ℕ) : ℝ) = 2 * a := by
    rw [Nat.cast_sub hxz.le]; exact hzx
  have hlog2a : log ((z - x : ℕ) : ℝ) = log 2 + A := by
    rw [hzsub, Real.log_mul (by norm_num) (by exact_mod_cast (show a ≠ 0 by omega))]
  -- log z ≥ M / 2
  have hlogxz : log (x:ℝ) ≤ log (z:ℝ) := Real.log_le_log hxR (by exact_mod_cast hxz.le)
  -- case y ≤ 2x or not
  rcases le_or_gt z (2 * x) with hz2 | hz2
  · have hlz : log (z:ℝ) ≤ (M + log 2) / 2 := by
      have : log (z:ℝ) ≤ log 2 + log (x:ℝ) := by
        rw [← Real.log_mul (by norm_num) hxR.ne']
        exact Real.log_le_log hzR (by exact_mod_cast hz2)
      linarith
    -- the gcd condition
    set g := Nat.gcd x z with hgdef
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left z hx0
    have hgd : g ∣ z - x := Nat.dvd_sub (Nat.gcd_dvd_right x z) (Nat.gcd_dvd_left x z)
    have hgle : (g:ℝ) ≤ 2 * a := by
      rw [← hzsub]; exact_mod_cast Nat.le_of_dvd (by omega) hgd
    have hbig : 30 ≤ log ((z / g : ℕ) : ℝ) := by
      rw [Nat.cast_div (Nat.gcd_dvd_right x z) (by exact_mod_cast hg0.ne'),
        Real.log_div hzR.ne' (by exact_mod_cast hg0.ne')]
      have hlg : log (g:ℝ) ≤ log 2 + A := by
        rw [← Real.log_mul (by norm_num) (by exact_mod_cast (show a ≠ 0 by omega))]
        exact Real.log_le_log (by exact_mod_cast hg0) hgle
      have hMbig : 2000 * n - n ≤ M := by nlinarith
      nlinarith
    have hpb := WindowPair.pair_bound hg hx0 hxz hbig
    rw [← hfx] at hpb
    have hr1 := log_rad_le n x (Dvd.intro _ hfx.symm)
    have hr2 := log_rad_le n z (Dvd.intro_left _ hfx.symm)
    have h2 := fact2_le n
    have h3 := fact3_le n
    have hfac : 0.464 * ((n.factorial.factorization 2 : ℝ) * log 2 +
        (n.factorial.factorization 3 : ℝ) * log 3) ≤ 0.464 * (n * 0.7 + n * 1.2) := by
      have l30 : 0 ≤ log (3:ℝ) := Real.log_nonneg (by norm_num)
      have f2 : (0:ℝ) ≤ n.factorial.factorization 2 := by positivity
      have f3 : (0:ℝ) ≤ n.factorial.factorization 3 := by positivity
      nlinarith
    rw [hlog2a] at hpb
    rw [l4] at hr1 hr2
    have hn2 : (n:ℝ) * log 2 ≤ n * 0.7 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
    have hMbig : 1999 * (n:ℝ) ≤ M := by
      have : (n:ℝ) * 2000 ≤ n * log n := mul_le_mul_of_nonneg_left hL (by linarith)
      linarith
    have hn4 : (2001:ℝ) ≤ n := by linarith
    linarith
  · -- z > 2x: then z < 4a, so n! = x z < z² < 16 a², contradicting log a < M/18
    have hz4 : (z:ℝ) < 4 * a := by
      have : (z:ℝ) > 2 * x := by exact_mod_cast hz2
      linarith
    have hlz : log (z:ℝ) < log 4 + A := by
      rw [← Real.log_mul (by norm_num) (by exact_mod_cast (show a ≠ 0 by omega))]
      exact Real.log_lt_log hzR hz4
    have hMbig : 2000 * n - n ≤ M := by nlinarith
    nlinarith

/-- For large `n`, a solution of `n! + a² = y²` with `a ≥ 1` has `n ≤ a`. -/
theorem dab_n_le_a (hg : Global Shape.Local) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a y : ℕ, 1 ≤ a → n.factorial + a ^ 2 = y ^ 2 → n ≤ a := by
  obtain ⟨N, hN⟩ := dab_log hg
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (ev_loggt 20)
  refine ⟨max (max N N2) 1, fun n hn a y ha hy => ?_⟩
  have h := hN n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) a y ha hy
  have hL := hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hfl := log_fact_ge n
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  by_contra hna; push Not at hna
  have haR : (a:ℝ) < n := by exact_mod_cast hna
  have hlog : log (a:ℝ) < log n := Real.log_lt_log (by exact_mod_cast ha) haR
  have hle := Real.log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
  have h20 : (n:ℝ) * 20 ≤ n * log n := mul_le_mul_of_nonneg_left hL (by linarith)
  nlinarith

theorem dab_log' : ∃ N : ℕ, ∀ n ≥ N, ∀ a y : ℕ, 1 ≤ a → n.factorial + a ^ 2 = y ^ 2 →
    log (n.factorial : ℝ) ≤ 18 * log (a:ℝ) := dab_log beal_global

theorem dab_n_le_a' : ∃ N : ℕ, ∀ n ≥ N, ∀ a y : ℕ, 1 ≤ a → n.factorial + a ^ 2 = y ^ 2 →
    n ≤ a := dab_n_le_a beal_global

end Dabrowski

