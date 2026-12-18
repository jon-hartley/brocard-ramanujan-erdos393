module

public import BrocardErdos.WindowCore
public import BrocardErdos.TwoAdic
public import BrocardErdos.PairHeight

@[expose] public section

/-!
# Theorem K: `f(n)/n → 1`

For every `ε > 0` there is `N` such that for all `n ≥ N`, if `n!` is the product of a set `S`
of at least two integers in `[a, a + K]` with `a ≥ 1`, then `K ≥ (1 - ε) n`.
Low windows are handled by the 2-adic bound `TwoAdic.two_adic_window`; high windows contain
few factors, and `WindowCore.high_core` (from `height3`) rules them out.
-/

open Real Filter Asymptotics Finset
open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard

namespace WindowFinal
open BrocardErdos.PairHeight

lemma log_fact_le (n : ℕ) : log (n.factorial : ℝ) ≤ n * log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Nat.factorial_le_pow n
  have hpos : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc log (n.factorial : ℝ) ≤ log ((n:ℝ) ^ n) := Real.log_le_log hpos (by exact_mod_cast h)
    _ = n * log n := by rw [Real.log_pow]

lemma log_fact_ge (n : ℕ) : n * log n - n ≤ log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hx : (0:ℝ) ≤ n := by positivity
  have h := Real.pow_div_factorial_le_exp (n:ℝ) hx n
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnp : (0:ℝ) < (n:ℝ) ^ n := by positivity
  have h2 : log ((n:ℝ) ^ n / n.factorial) ≤ n := by
    calc log ((n:ℝ) ^ n / n.factorial) ≤ log (exp n) := Real.log_le_log (by positivity) h
      _ = n := Real.log_exp _
  rw [Real.log_div hnp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma card_log_le (n a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ x ∈ S, a ≤ x)
    (hprod : ∏ x ∈ S, x = n.factorial) : (S.card : ℝ) * log a ≤ log (n.factorial : ℝ) := by
  have h := Finset.pow_card_le_prod S (fun x => x) a hS
  rw [hprod] at h
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have : log ((a:ℝ) ^ S.card) ≤ log (n.factorial : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rwa [Real.log_pow] at this

lemma natlog_le (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * log n := by
  have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h1 : log ((2:ℝ) ^ Nat.log 2 n) ≤ log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow] at h1
  have l2 := Real.log_two_gt_d9
  have hl : (0:ℝ) ≤ Nat.log 2 n := by positivity
  nlinarith

-- eventually statements
lemma ev_log (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ c * n := by
  have h := (isLittleO_log_id_atTop.def hc)
  have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1:ℝ)))
  filter_upwards [h2] with n hn
  obtain ⟨h1, h3⟩ := hn
  simp only [id, Real.norm_eq_abs] at h1
  have : 0 ≤ (n:ℝ) := by positivity
  rw [abs_of_nonneg this] at h1
  exact (le_abs_self _).trans h1

lemma ev_logsq (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, log (n:ℝ) ^ 2 ≤ c * n := by
  have h := ((isLittleO_pow_log_id_atTop (n := 2)).def hc)
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2] with n hn
  simp only [id, Real.norm_eq_abs] at hn
  have : 0 ≤ (n:ℝ) := by positivity
  rw [abs_of_nonneg this, abs_of_nonneg (by positivity)] at hn
  exact hn

lemma ev_loglog (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, log (log (n:ℝ)) ≤ c * log n := by
  have h := ((isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).def hc)
  have h' := h.and (tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))
  have h2 := tendsto_natCast_atTop_atTop.eventually h'
  filter_upwards [h2] with n hn
  obtain ⟨h1, h3⟩ := hn
  simp only [Function.comp, id, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ log n)] at h1
  exact (le_abs_self _).trans h1

lemma ev_loggt (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ log (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop B))

lemma ev_lin (B c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, B ≤ c * n := by
  have : Tendsto (fun n : ℕ => c * (n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop hc
  exact this.eventually (eventually_ge_atTop B)


set_option maxHeartbeats 4000000 in
/-- The final real-number contradiction for a high window, with all inputs as hypotheses. -/
lemma final_contra (n ℓ t ε C B Lf La : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 1 ≤ n)
    (hℓ1 : 1 ≤ ℓ) (hC : C = 6 / ε) (hB : B = 12 + 5 * log C)
    (ht2 : 2 ≤ t) (hcl : t * La ≤ Lf) (hfu : Lf ≤ n * ℓ) (hfl : n * ℓ - n ≤ Lf)
    (hLa : ε * n / 4 * log 2 ≤ La)
    (hcore : 0.1306 * Lf ≤ 0.33 + (t - 1) * (2.262 * ℓ + 6 * log 6 + 4.666)
      + 0.928 * n * log 6 + 2.928 * (n * log 4 * (2 + log t)))
    (P5 : ℓ ^ 2 ≤ ε / 120 * n) (P6 : log ℓ ≤ 0.01 * ℓ) (P7 : 12.5 * B + 1 ≤ ℓ) : False := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have hC6 : 6 ≤ C := by rw [hC, le_div_iff₀ hε]; linarith
  have logC : 0 ≤ log C := Real.log_nonneg (by linarith)
  have hnpos : (0:ℝ) < n := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  -- t ≤ C ℓ
  have htC : t ≤ C * ℓ := by
    have h0 : ε * n / 6 ≤ ε * n / 4 * log 2 := by
      have : 0 ≤ ε * n := by positivity
      nlinarith
    have ht0 : 0 ≤ t := by linarith
    have h1 : t * (ε * n / 6) ≤ n * ℓ := by
      have := mul_le_mul_of_nonneg_left h0 ht0
      have := mul_le_mul_of_nonneg_left hLa ht0
      linarith
    have e1 : (t * ε) * n = 6 * (t * (ε * n / 6)) := by ring
    have e2 : (6 * ℓ) * n = 6 * (n * ℓ) := by ring
    have h2 : (t * ε) * n ≤ (6 * ℓ) * n := by rw [e1, e2]; linarith
    have h3 : t * ε ≤ 6 * ℓ := le_of_mul_le_mul_right h2 hnpos
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  have hlogt : log t ≤ log C + 0.01 * ℓ := by
    have h1 : log t ≤ log (C * ℓ) := Real.log_le_log (by linarith) htC
    rw [Real.log_mul (by linarith) (by linarith)] at h1
    linarith
  have l6 : log (6:ℝ) ≤ 3 * log 2 := by
    have : log (6:ℝ) ≤ log ((2:ℝ) ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have l60 : 0 ≤ log (6:ℝ) := Real.log_nonneg (by norm_num)
  have l4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlt0 : 0 ≤ log t := Real.log_nonneg (by linarith)
  have hCε : C * ε = 6 := by rw [hC]; field_simp
  have hX0 : 0 ≤ 2.262 * ℓ + 6 * log 6 + 4.666 := by linarith
  have hX : 2.262 * ℓ + 6 * log 6 + 4.666 ≤ 20 * ℓ := by linarith
  have hE1 : (t - 1) * (2.262 * ℓ + 6 * log 6 + 4.666) ≤ 1 * n := by
    have ht1 : t - 1 ≤ C * ℓ := by linarith
    have h2 : (t - 1) * (2.262 * ℓ + 6 * log 6 + 4.666) ≤ (C * ℓ) * (20 * ℓ) :=
      mul_le_mul ht1 hX hX0 (by positivity)
    have h4 : (C * ℓ) * (20 * ℓ) ≤ 20 * C * (ε / 120 * n) := by
      have : (C * ℓ) * (20 * ℓ) = 20 * C * ℓ ^ 2 := by ring
      rw [this]; apply mul_le_mul_of_nonneg_left P5; positivity
    have h5 : 20 * C * (ε / 120 * n) = 20 * (C * ε) / 120 * n := by ring
    rw [hCε] at h5
    linarith
  have hE2 : 2.928 * (n * log 4 * (2 + log t)) ≤ 4.1 * n * (2 + log C) + 0.041 * n * ℓ := by
    have hY : 2 + log t ≤ 2 + log C + 0.01 * ℓ := by linarith
    have hl4 : log (4:ℝ) ≤ 1.3864 := by rw [l4]; linarith
    have hl40 : 0 ≤ log (4:ℝ) := by rw [l4]; linarith
    have hZ0 : 0 ≤ 2 + log C + 0.01 * ℓ := by positivity
    have k1 : n * log 4 * (2 + log t) ≤ n * log 4 * (2 + log C + 0.01 * ℓ) :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    have k2 : n * log 4 * (2 + log C + 0.01 * ℓ) ≤ n * 1.3864 * (2 + log C + 0.01 * ℓ) := by
      apply mul_le_mul_of_nonneg_right _ hZ0
      exact mul_le_mul_of_nonneg_left hl4 hnpos.le
    have k3 : 2.928 * (n * 1.3864 * (2 + log C + 0.01 * ℓ))
        ≤ 4.1 * n * (2 + log C) + 0.041 * n * ℓ := by
      have : 0 ≤ n * (2 + log C) := by positivity
      have : 0 ≤ n * ℓ := by positivity
      nlinarith
    linarith
  have hE3 : 0.928 * n * log 6 ≤ 2 * n := by nlinarith
  have hmain : 0.1306 * (n * ℓ - n) ≤ 0.33 + 1 * n + 2 * n
      + (4.1 * n * (2 + log C) + 0.041 * n * ℓ) := by linarith
  have hnlogC : 0 ≤ n * log C := by positivity
  have hfin : n * (0.0896 * ℓ) ≤ n * B := by rw [hB]; nlinarith
  have h7 : 0.0896 * ℓ ≤ B := le_of_mul_le_mul_left hfin hnpos
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  linarith

theorem window_ratio_le_one (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset ℕ) (a K : ℕ), 1 ≤ a → 2 ≤ S.card →
      (∀ x ∈ S, a ≤ x ∧ x ≤ a + K) → ∏ x ∈ S, x = n.factorial → (1 - ε) * n ≤ K := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have l2 : 0 < log (2:ℝ) := by linarith
  set C : ℝ := 6 / ε with hC
  have hC6 : 6 ≤ C := by rw [hC, le_div_iff₀ hε]; linarith
  have logC : 0 ≤ log C := Real.log_nonneg (by linarith)
  set B : ℝ := 12 + 5 * log C with hB
  have ev := (((((((ev_lin 8 ε hε).and (ev_log (ε * log 2 / 8) (by positivity))).and
    (ev_lin (46 * log 2) (ε * log 2 / 8) (by positivity))).and (ev_log (ε / 16) (by positivity))).and
    (ev_logsq (ε / 120) (by positivity))).and (ev_loglog 0.01 (by norm_num))).and
    (ev_loggt (12.5 * B + 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  refine ⟨N, fun n hn S a K ha hcard hS hprod => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨P1, P2⟩, P3⟩, P4⟩, P5⟩, P6⟩, P7⟩ := hN n hn
  clear hN ev
  have hBnn : 0 ≤ B := by rw [hB]; linarith
  have hlogn : 1 ≤ log (n:ℝ) := by
    have : 0 ≤ 12.5 * B := by positivity
    linarith
  have hn1 : 1 ≤ n := by
    by_contra h; push Not at h
    have : n = 0 := by omega
    rw [this] at hlogn; simp at hlogn; linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  -- the split
  set m := ⌊ε * n / 2⌋₊ with hm
  have hm1 : ε * n / 2 - 1 ≤ (m:ℝ) := by
    have := Nat.lt_floor_add_one (ε * n / 2); linarith
  have hm2 : (m:ℝ) ≤ ε * n / 2 := Nat.floor_le (by positivity)
  -- 2^m ≥ 2^44 n
  have hpow : 2 ^ 44 * n ≤ 2 ^ m := by
    have key : log ((2:ℝ) ^ 44 * n) ≤ log ((2:ℝ) ^ m) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hh := mul_le_mul_of_nonneg_right hm1 l2.le
      push_cast
      nlinarith
    have := (Real.log_le_log_iff (by positivity) (by positivity)).mp key
    exact_mod_cast this
  rcases Nat.lt_or_ge (a + K) (2 ^ (m + 1)) with hlow | hhigh
  · -- low window: the 2-adic bound
    have hlog : Nat.log 2 (a + K) ≤ m := by
      have := Nat.log_lt_of_lt_pow (by omega) hlow; omega
    have hb := TwoAdic.two_adic_window S ha (by omega) hS hprod
    have hd := TwoAdic.digitSum_le_log n
    have hnat : n ≤ K + m + 3 + Nat.log 2 n := by
      have : a + K - a = K := by omega
      rw [this] at hb; omega
    have hR : (n:ℝ) ≤ K + m + 3 + (Nat.log 2 n : ℝ) := by exact_mod_cast hnat
    have := natlog_le n hn1
    nlinarith
  · -- high window: contradiction
    by_contra hK
    push Not at hK
    have hKn : K + 1 ≤ n := by
      have : (K:ℝ) + 1 ≤ n := by nlinarith
      exact_mod_cast this
    have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hnm : n ≤ 2 ^ m := le_trans (Nat.le_mul_of_pos_left n (by positivity)) hpow
    have ha2 : 2 ^ m ≤ a := by omega
    have hKa : K ≤ a := by omega
    have hbig : ∀ x ∈ S, ∀ y ∈ S, x < y → 30 ≤ log ((y / Nat.gcd x y : ℕ) : ℝ) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := by have := (hS x hx).1; omega
      have hg0 : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx0
      have hgd : Nat.gcd x y ∣ y - x := Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
      have hgle : Nat.gcd x y ≤ n := by
        have := Nat.le_of_dvd (by omega) hgd
        have h1 := (hS y hy).2; have h2 := (hS x hx).1; omega
      have hdiv : y / n ≤ y / Nat.gcd x y := Nat.div_le_div_left hgle hg0
      have hy44 : 2 ^ 44 ≤ y / n := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have := (hS y hy).1; omega
      have h44 : 2 ^ 44 ≤ y / Nat.gcd x y := hy44.trans hdiv
      have : log ((2:ℝ) ^ 44) ≤ log ((y / Nat.gcd x y : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h44)
      rw [Real.log_pow] at this
      push_cast at this; nlinarith
    have hcore := WindowCore.high_core beal_global n a K S hS ha hKa hKn hcard hprod hbig
    -- number of factors
    have htR : (2:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    have hcl := card_log_le n a S ha (fun x hx => (hS x hx).1) hprod
    have hloga : (m:ℝ) * log 2 ≤ log (a:ℝ) := by
      have : log ((2:ℝ) ^ m) ≤ log (a:ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast ha2)
      rwa [Real.log_pow] at this
    have hfu := log_fact_le n
    have hfl := log_fact_ge n
    have hloga2 : ε * n / 4 * log 2 ≤ log (a:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hm1 l2.le
      nlinarith
    exact final_contra (n:ℝ) (log n) (S.card : ℝ) ε C B (log (n.factorial : ℝ)) (log (a:ℝ))
      hε hε1 hnR hlogn hC hB htR hcl hfu hfl hloga2 hcore P5 P6 P7

theorem window_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset ℕ) (a K : ℕ), 1 ≤ a → 2 ≤ S.card →
      (∀ x ∈ S, a ≤ x ∧ x ≤ a + K) → ∏ x ∈ S, x = n.factorial → (1 - ε) * n ≤ K := by
  obtain ⟨N, hN⟩ := window_ratio_le_one (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨N, fun n hn S a K ha hc hS hp => ?_⟩
  have := hN n hn S a K ha hc hS hp
  have : (1 - ε) * (n:ℝ) ≤ (1 - min ε 1) * n :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (by positivity)
  linarith

end WindowFinal

