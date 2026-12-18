module

public import BrocardErdos.Erdos393Gap
public import BrocardErdos.GapLemmas

@[expose] public section

/-!
# Erdős Problem #393: `n − f(n) ≤ (2 + δ) log₂ n` eventually (Theorem J(b))

* `no_high`: for large `n`, a window `[a, a + K]` for `n!` with `K + 1 ≤ n` ends below
  `2^(⌊ε n / 2⌋ + 1)`. This is the high-window case of `WindowFinal.window_ratio_le_one`
  (from `height3`), stated on its own.
* `count_bound` then forces at least about `n/2` factors, so `a ≤ n^(2+o(1))`, and
  `kummer_window` (`d! ∣ choose b n`) gives `n − 1 − K ≤ log₂ b + s₂(n − 1 − K)`.
-/

open Real Filter Finset
open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard
open WindowFinal

namespace Erdos393GapUpper
open BrocardErdos.PairHeight

open Erdos393Limit

set_option maxHeartbeats 4000000 in
theorem no_high (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset ℕ) (a K : ℕ), 1 ≤ a → 2 ≤ S.card →
      (∀ x ∈ S, a ≤ x ∧ x ≤ a + K) → ∏ x ∈ S, x = n.factorial → K + 1 ≤ n →
      a + K < 2 ^ (⌊ε * n / 2⌋₊ + 1) := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  have l2 : 0 < log (2:ℝ) := by linarith
  set C : ℝ := 6 / ε with hC
  have hC6 : 6 ≤ C := by rw [hC, le_div_iff₀ hε]; linarith
  have logC : 0 ≤ log C := Real.log_nonneg (by linarith)
  set B : ℝ := 12 + 5 * log C with hB
  have ev := (((ev_lin (46 * log 2) (ε * log 2 / 8) (by positivity)).and
    (ev_logsq (ε / 120) (by positivity))).and (ev_loglog 0.01 (by norm_num))).and
    (ev_loggt (12.5 * B + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  refine ⟨N, fun n hn S a K ha hcard hS hprod hKn => ?_⟩
  obtain ⟨⟨⟨P3, P5⟩, P6⟩, P7⟩ := hN n hn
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
  set m := ⌊ε * n / 2⌋₊ with hm
  have hm1 : ε * n / 2 - 1 ≤ (m:ℝ) := by
    have := Nat.lt_floor_add_one (ε * n / 2); linarith
  have hpow : 2 ^ 44 * n ≤ 2 ^ m := by
    have key : log ((2:ℝ) ^ 44 * n) ≤ log ((2:ℝ) ^ m) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hh := mul_le_mul_of_nonneg_right hm1 l2.le
      push_cast
      nlinarith
    have := (Real.log_le_log_iff (by positivity) (by positivity)).mp key
    exact_mod_cast this
  by_contra hhigh
  push Not at hhigh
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
  have htR : (2:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hcl := card_log_le n a S ha (fun x hx => (hS x hx).1) hprod
  have hfu := log_fact_le n
  have hfl := log_fact_ge n
  have hloga2 : ε * n / 4 * log 2 ≤ log (a:ℝ) := by
    have hloga : (m:ℝ) * log 2 ≤ log (a:ℝ) := by
      have : log ((2:ℝ) ^ m) ≤ log (a:ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast ha2)
      rwa [Real.log_pow] at this
    have hh := mul_le_mul_of_nonneg_right hm1 l2.le
    nlinarith
  exact final_contra (n:ℝ) (log n) (S.card : ℝ) ε C B (log (n.factorial : ℝ)) (log (a:ℝ))
    hε hε1 hnR hlogn hC hB htR hcl hfu hfl hloga2 hcore P5 P6 P7

/-- `Nat.log 2 x · log 2 ≤ log x`. -/
lemma natlog_mul_le (x : ℕ) (hx : x ≠ 0) : (Nat.log 2 x : ℝ) * log 2 ≤ log x := by
  have h := Nat.pow_log_le_self 2 hx
  have h1 : log ((2:ℝ) ^ Nat.log 2 x) ≤ log x :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rwa [Real.log_pow] at h1

set_option maxHeartbeats 4000000 in
/-- **Theorem J(b).** For every `δ > 0`, eventually `n ≤ f(n) + (2 + δ) log₂ n`. -/
theorem gap_upper (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ≤ f n + (2 + δ) * Real.logb 2 n := by
  have l2g := Real.log_two_gt_d9
  have l2l := Real.log_two_lt_d9
  set q := log (2:ℝ) with hq
  have hq0 : 0 < q := by linarith
  set ε : ℝ := min (1/8) (δ/48) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε8 : ε ≤ 1/8 := min_le_left _ _
  have hεδ : ε ≤ δ/48 := min_le_right _ _
  obtain ⟨N1, hN1⟩ := no_high ε hε (by linarith)
  have l10 : 0 < log (10:ℝ) := Real.log_pos (by norm_num)
  have ev := (((ev_log (ε / 8) (by positivity)).and (ev_lin 8 ε hε)).and
     (ev_loglog (δ / 8) (by positivity))).and
     (ev_loggt (8 * (log 10 + 1) / δ + 8 * q / δ + 2))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp ev
  refine ⟨max (max N1 N2) 3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨⟨⟨E1, E2⟩, E3⟩, E4⟩ := hN2 n hn2
  clear hN2 ev
  set L := log (n:ℝ) with hL
  have hδL : 8 * (log 10 + 1) / δ + 8 * q / δ ≤ L := by linarith
  have hL2 : 2 ≤ L := by
    have : 0 ≤ 8 * (log 10 + 1) / δ + 8 * q / δ := by positivity
    linarith
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
  -- the optimal window
  have hne : {K | IsWindow n K}.Nonempty := ⟨n - 2, window_trivial n hn3⟩
  have hw : IsWindow n (f n) := Nat.sInf_mem hne
  obtain ⟨S, a, ha, hc, hS, hp⟩ := hw
  have hKle : f n ≤ n - 2 := f_le n hn3
  set K := f n with hK
  have hhigh := hN1 n hn1 S a K ha hc hS hp (by omega)
  set m := ⌊ε * n / 2⌋₊ with hm
  have hlogb : Nat.log 2 (a + K) ≤ m := by
    have := Nat.log_lt_of_lt_pow (by omega) hhigh; omega
  have hmR : (m:ℝ) ≤ ε * n / 2 := Nat.floor_le (by positivity)
  -- many factors
  have hcount := GapLemmas.count_bound S ha (b := a + K) hS hp
  have hds := TwoAdic.digitSum_le_log n
  have hnl : (Nat.log 2 n : ℝ) * q ≤ L := natlog_mul_le n (by omega)
  have hK2 : (a + K - a) / 2 * 2 ≤ K := by omega
  set t := S.card with ht
  have hcountR : (n:ℝ) ≤ t + K / 2 + m + 4 + Nat.log 2 n := by
    have h1 : n ≤ t + (a + K - a) / 2 + m + 4 + Nat.log 2 n := by omega
    have h2 : (((a + K - a) / 2 : ℕ) : ℝ) ≤ (K:ℝ) / 2 := by
      have : (((a + K - a) / 2 : ℕ) : ℝ) * 2 ≤ K := by exact_mod_cast hK2
      linarith
    have h3 : (n:ℝ) ≤ t + (((a + K - a) / 2 : ℕ) : ℝ) + m + 4 + Nat.log 2 n := by exact_mod_cast h1
    linarith
  have hKn : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hlogn_small : (Nat.log 2 n : ℝ) ≤ ε * n / 2 := by
    have : (Nat.log 2 n : ℝ) * q ≤ ε / 8 * n := le_trans hnl E1
    have hq6 : (0.6:ℝ) ≤ q := by linarith
    have h0 : (0:ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have htlow : (n:ℝ) * (1 - 3 * ε) / 2 ≤ t := by nlinarith
  -- the start of the window is below n^(2+o(1))
  have hcl := card_log_le n a S ha (fun x hx => (hS x hx).1) hp
  have hfu := log_fact_le n
  have hla0 : 0 ≤ log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  set la := log (a:ℝ) with hla
  have hla1 : la * (1 - 3 * ε) ≤ 2 * L := by
    have h1 : la * ((n:ℝ) * (1 - 3 * ε) / 2) ≤ la * t := mul_le_mul_of_nonneg_left htlow hla0
    have h2 : la * t ≤ n * L := by rw [mul_comm]; linarith
    have hnpos : (0:ℝ) < n := by linarith
    have : (la * (1 - 3 * ε)) * n ≤ (2 * L) * n := by nlinarith
    exact le_of_mul_le_mul_right this hnpos
  have hla2 : la ≤ 2 * L * (1 + 6 * ε) := by
    have hprod1 : 1 ≤ (1 + 6 * ε) * (1 - 3 * ε) := by nlinarith
    have hL0 : 0 ≤ L := by linarith
    nlinarith
  set b := a + K with hb
  have hbpos : (0:ℝ) < b := by have : 1 ≤ b := by omega
                               exact_mod_cast (show 0 < b by omega)
  have hlb : log (b:ℝ) ≤ q + 2 * L * (1 + 6 * ε) := by
    rcases Nat.le_total a n with han | han
    · have hb2 : (b:ℝ) ≤ 2 * n := by
        have : b ≤ 2 * n := by omega
        exact_mod_cast this
      have := Real.log_le_log hbpos hb2
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have : L ≤ 2 * L * (1 + 6 * ε) := by nlinarith
      linarith
    · have hb2 : (b:ℝ) ≤ 2 * a := by
        have : b ≤ 2 * a := by omega
        exact_mod_cast this
      have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have := Real.log_le_log hbpos hb2
      rw [Real.log_mul (by norm_num) ha0.ne'] at this
      linarith
  have hbl : (Nat.log 2 b : ℝ) * q ≤ log (b:ℝ) := natlog_mul_le b (by omega)
  -- Kummer
  set d := n - 1 - K with hd
  have hdK : d + 1 + (b - a) = n := by omega
  have hk := GapLemmas.kummer_window S ha (show a ≤ b by omega) hS hp hdK
  have hdd := TwoAdic.digitSum_le_log d
  have hd1 : 1 ≤ d := by omega
  have hdl : (Nat.log 2 d : ℝ) * q ≤ log (d:ℝ) := natlog_mul_le d (by omega)
  have hdR : (d:ℝ) + 1 + K = n := by exact_mod_cast (show d + 1 + K = n by omega)
  have hkR : (d:ℝ) ≤ Nat.log 2 b + Nat.log 2 d + 1 := by
    have : d ≤ Nat.log 2 b + Nat.log 2 d + 1 := by omega
    exact_mod_cast this
  -- crude bound d ≤ 10 L
  have hdn : Nat.log 2 d ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have hdnR : (Nat.log 2 d : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hdn
  have hd10 : (d:ℝ) ≤ 10 * L := by
    have h1 : (d:ℝ) * q ≤ log b + L + q := by nlinarith
    have h2 : 2 * L * (1 + 6 * ε) ≤ 4 * L := by nlinarith
    have h3 : (d:ℝ) * q ≤ 2 * q + 5 * L := by nlinarith
    nlinarith
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd1
  have hlogd : log (d:ℝ) ≤ log 10 + log L := by
    have := Real.log_le_log hdpos hd10
    rwa [Real.log_mul (by norm_num) (by linarith)] at this
  -- final
  have key : ((n:ℝ) - K) * q ≤ (2 + δ) * L := by
    have h1 : (d:ℝ) * q ≤ log b + log 10 + log L + q := by nlinarith
    have h2 : 2 * L * (1 + 6 * ε) ≤ 2 * L + δ / 4 * L := by nlinarith
    have h3 : 3 * q + log 10 ≤ 5 * δ / 8 * L := by
      have hh : 8 * (log 10 + 1) / δ + 8 * q / δ ≤ L := hδL
      have e : (8 * (log 10 + 1) / δ + 8 * q / δ) * δ = 8 * (log 10 + 1) + 8 * q := by
        field_simp
      nlinarith
    have hnK : (n:ℝ) - K = d + 1 := by linarith
    rw [hnK]
    nlinarith
  have hlogb2 : Real.logb 2 n = L / q := rfl
  rw [hlogb2]
  have : ((n:ℝ) - K) ≤ (2 + δ) * L / q := by rw [le_div_iff₀ hq0]; linarith
  rw [mul_div_assoc] at this
  linarith

/-- **`f(n) = n − O(log n)`:** eventually `n ≤ f(n) + 3 log₂ n`. -/
theorem gap_le_three_log2 : ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ≤ f n + 3 * Real.logb 2 n := by
  obtain ⟨N, hN⟩ := gap_upper 1 one_pos
  exact ⟨N, fun n hn => by have := hN n hn; norm_num at this ⊢; linarith⟩

end Erdos393GapUpper

