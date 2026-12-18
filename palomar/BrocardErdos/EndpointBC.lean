module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section

/-!
# The numerical endpoints of Theorems B and C

`FactorPairs.boundB` and `boundC` bound a weighted sum of `log x`, `log (x+1)`, …
by a quantity that grows like `n`. Here we show that the weighted sum grows like `n log n`, so the
bound fails once `n ≥ 10^6` (Theorem B) or `n ≥ 50000` (Theorem C).
The three estimates used are `log n! ≥ n log n - n`, `log primorial(n) ≤ n log 4` and
`log (C(n, ⌊n/2⌋)(n+1)) ≤ n log 2 + log (n+1)`.
-/

open Real

namespace EndpointBC

lemma log_factorial_lower (n : ℕ) : (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hexp := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hlog : log ((n : ℝ) ^ n / n.factorial) ≤ n := by
    simpa using Real.log_le_log (by positivity) hexp
  rw [Real.log_div hpow.ne' hfac.ne', Real.log_pow] at hlog
  linarith

lemma log_primorial_le (n : ℕ) : log (primorial n : ℝ) ≤ n * log 4 := by
  have hpos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hle : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  simpa [Real.log_pow] using Real.log_le_log hpos hle

lemma log_central_le (n : ℕ) :
    log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) ≤ n * log 2 + log ((n : ℝ) + 1) := by
  have hc : (0 : ℝ) < n.choose (n / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hc2 : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n _
  have h1 : log (n.choose (n / 2) : ℝ) ≤ n * log 2 := by
    simpa [Real.log_pow] using Real.log_le_log hc hc2
  push_cast
  rw [Real.log_mul hc.ne' (by positivity)]
  linarith

/-- Numerical constants, checked by OpenAI's `beal_num`. -/
lemma consts : log 2 < 0.6932 ∧ log 3 < 1.0987 ∧ (13.8 : ℝ) ≤ log 1000000 ∧ (10.8 : ℝ) ≤ log 50000 := by
  refine ⟨by beal_num, by beal_num, by beal_num, by beal_num⟩

lemma log_succ_le {n : ℕ} (h : (1 : ℝ) ≤ n) : log ((n : ℝ) + 1) ≤ log n + 1 := by
  have h2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by norm_num) (by positivity)] at this
  have := consts.1
  linarith

/-- Theorem B fails the pair bound for `n ≥ 10^6`. -/
theorem endpointB {n x : ℕ} (hn : 1000000 ≤ n) (hx : 0 < x) (hf : n.factorial = x * (x+1)) :
    2 * max (log ((x+1:ℕ):ℝ) / 3) 10 + 4.666 <
      0.464 * (log x + log ((x+1:ℕ):ℝ)) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 := by
  obtain ⟨l2, l3, l6, -⟩ := consts
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : (13.8 : ℝ) ≤ log n := l6.trans (Real.log_le_log (by norm_num) hnR)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
  set M := log (n.factorial : ℝ)
  have hM : log x + log ((x + 1 : ℕ) : ℝ) = M := by
    rw [← Real.log_mul hx0.ne' hy0.ne']; congr 1; exact_mod_cast hf.symm
  -- log (x+1) ≤ (M + log 2) / 2, since (x+1)^2 ≤ 2 x (x+1)
  have hy : log ((x + 1 : ℕ) : ℝ) ≤ log x + log 2 := by
    rw [← Real.log_mul hx0.ne' (by norm_num)]
    exact Real.log_le_log hy0 (by push_cast; linarith)
  have hMn : (n : ℝ) * log n - n ≤ M := log_factorial_lower n
  have hMn' : 12.8 * (n : ℝ) ≤ M := by nlinarith
  have hP := log_primorial_le n
  have hC := log_central_le n
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hs := log_succ_le (show (1 : ℝ) ≤ n by linarith)
  have hln : log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hmax : max (log ((x + 1 : ℕ) : ℝ) / 3) 10 ≤ log ((x + 1 : ℕ) : ℝ) / 3 + 10 := by
    have : 0 ≤ log ((x + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
    exact max_le (by linarith) (by linarith)
  have hl3 : 0 ≤ log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
  rw [hM]
  nlinarith [hlogn, hy, hM, hMn', hP, hC, h4, hs, hln, hmax]

/-- Theorem C fails the pair bound for `n ≥ 50000`. -/
theorem endpointC {n x : ℕ} (hn : 50000 ≤ n) (hx : 0 < x) (hf : n.factorial = x * (x+1) * (x+2)) :
    2 * max (log (((x+1)^2:ℕ):ℝ) / 3) 10 + 4.666 <
      0.464 * (log ((x*(x+2):ℕ):ℝ) + log (((x+1)^2:ℕ):ℝ)) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 := by
  obtain ⟨l2, l3, -, l5⟩ := consts
  have hnR : (50000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : (10.8 : ℝ) ≤ log n := l5.trans (Real.log_le_log (by norm_num) hnR)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hy0 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
  have hA0 : (0 : ℝ) < ((x * (x + 2) : ℕ) : ℝ) := by
    have : 0 < x * (x + 2) := Nat.mul_pos hx (by omega)
    exact_mod_cast this
  set M := log (n.factorial : ℝ)
  set L := log ((x + 1 : ℕ) : ℝ)
  have hsq : log (((x + 1) ^ 2 : ℕ) : ℝ) = 2 * L := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hsum : log ((x * (x + 2) : ℕ) : ℝ) + log (((x + 1) ^ 2 : ℕ) : ℝ) = M + L := by
    rw [← Real.log_mul hA0.ne' (by positivity), ← Real.log_mul hfac.ne' hy0.ne']
    congr 1
    have : x * (x + 2) * (x + 1) ^ 2 = n.factorial * (x + 1) := by rw [hf]; ring
    exact_mod_cast this
  -- (x+1)^3 = n! + (x+1) ≤ 2 n!
  have hcube : 3 * L ≤ M + log 2 := by
    have hd : x + 1 ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos n) ⟨x * (x + 2), by rw [hf]; ring⟩
    have hc : (x + 1) ^ 3 ≤ 2 * n.factorial := by
      have : (x + 1) ^ 3 = n.factorial + (x + 1) := by rw [hf]; ring
      omega
    have hcR : ((x + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (n.factorial : ℝ) := by exact_mod_cast hc
    have := Real.log_le_log (by positivity) hcR
    rw [Real.log_pow, Real.log_mul (by norm_num) hfac.ne', Nat.cast_ofNat] at this
    linarith
  have hMn : (n : ℝ) * log n - n ≤ M := log_factorial_lower n
  have hMn' : 9.8 * (n : ℝ) ≤ M := by nlinarith
  have hP := log_primorial_le n
  have hC := log_central_le n
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hs := log_succ_le (show (1 : ℝ) ≤ n by linarith)
  have hln : log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hL0 : 0 ≤ L := Real.log_nonneg (by push_cast; linarith)
  have hmax : max (2 * L / 3) 10 ≤ 2 * L / 3 + 10 := max_le (by linarith) (by linarith)
  have hl3 : 0 ≤ log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
  rw [hsum, hsq]
  nlinarith [hlogn, hcube, hMn', hP, hC, h4, hs, hln, hmax]

end EndpointBC
