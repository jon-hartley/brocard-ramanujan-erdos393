module

public import BrocardErdos.PairRefined

@[expose] public section

/-!
# Theorem K, step 2: the pair bound for two elements `x < y` of a window
-/

open Real OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard.Three
open BrocardErdos.PairHeight OAI.NumberTheory.Beal.Cyclic.Brocard OAI.NumberTheory.Beal UniqueFactorizationMonoid

namespace WindowPair

lemma log_nat_mono {m k : ℕ} (hm : 0 < m) (h : m ≤ k) : log (m:ℝ) ≤ log (k:ℝ) :=
  Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

lemma fact_le_of_dvd {m k : ℕ} (hk : k ≠ 0) (h : m ∣ k) (p : ℕ) :
    m.factorization p ≤ k.factorization p :=
  (Nat.factorization_le_iff_dvd (by rintro rfl; simp at h; exact hk h) hk).mpr h p

theorem pair_bound (hg : Global Shape.Local) {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hbig : 30 ≤ log ((y / Nat.gcd x y : ℕ) : ℝ)) :
    0.464 * (log (x:ℝ) + log (y:ℝ)) - (0.928 + 4/3) * log ((y - x : ℕ) : ℝ)
      - 0.464 * (((x*y).factorization 2 : ℝ) * log 2 + ((x*y).factorization 3 : ℝ) * log 3)
      - 6 * log 6 - 1.464 * (log ((radical x : ℕ) : ℝ) + log ((radical y : ℕ) : ℝ))
      ≤ (2/3) * log (y:ℝ) + 4.666 := by
  set g := Nat.gcd x y with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left y hx
  set u := x / g with hu
  set v := y / g with hv
  have hxu : x = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hyv : y = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have hy0 : 0 < y := by omega
  have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with h | h; · rw [h] at hxu; omega
                         · exact h
  have hv0 : 0 < v := by rcases Nat.eq_zero_or_pos v with h | h; · rw [h] at hyv; omega
                         · exact h
  have huv : u < v := by
    by_contra hc; push Not at hc
    have : g * v ≤ g * u := Nat.mul_le_mul_left g hc
    omega
  set d := v - u with hd
  have hd0 : 0 < d := by omega
  have hvd : v = u + d := by omega
  have cuv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg0
  have cud : u.Coprime d := by
    have : u.Coprime (d + u) := by rw [show d + u = v by omega]; exact cuv
    exact Nat.coprime_add_self_right.mp this
  have cvd : v.Coprime d := by
    have : d.Coprime (u + d) := by
      have h1 : d.Coprime u := cud.symm
      rw [Nat.add_comm]; exact Nat.coprime_self_add_right.mpr h1
    rw [← hvd] at this; exact this.symm
  have hps : PrimitiveSum u v d := ⟨hu0, hv0, hd0, cuv, cvd, cud, Or.inr (Or.inl hvd)⟩
  have hpr := PairRefined.pair_refined hg hps hvd
  -- the gap
  have hgap : y - x = g * d := by rw [hxu, hyv, hd, Nat.mul_sub]
  have hgd : g ≤ y - x := by rw [hgap]; exact Nat.le_mul_of_pos_right g hd0
  have hdle : d ≤ y - x := by rw [hgap]; exact Nat.le_mul_of_pos_left d hg0
  have hgapR : 0 < y - x := by omega
  -- logs
  have Lg : log (g:ℝ) ≤ log ((y - x : ℕ):ℝ) := log_nat_mono hg0 hgd
  have hxyR : log ((x*y : ℕ):ℝ) = log (x:ℝ) + log (y:ℝ) := by
    push_cast; exact Real.log_mul (by positivity) (by positivity)
  have huvR : log ((u*v : ℕ):ℝ) = log (x:ℝ) + log (y:ℝ) - 2 * log (g:ℝ) := by
    have e : ((x:ℝ)) * y = (g:ℝ)^2 * ((u*v : ℕ):ℝ) := by
      rw [hxu, hyv]; push_cast; ring
    have h1 : log ((x:ℝ) * y) = log ((g:ℝ)^2) + log ((u*v : ℕ):ℝ) := by
      rw [e]; exact Real.log_mul (by positivity) (by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    push_cast at h1 ⊢; linarith
  have hvle : log (v:ℝ) ≤ log (y:ℝ) := log_nat_mono hv0 (by rw [hyv]; exact Nat.le_mul_of_pos_left v hg0)
  have hmax : max (log (v:ℝ) / 3) 10 = log (v:ℝ) / 3 := by
    apply max_eq_left
    have : 30 ≤ log (v:ℝ) := hbig
    linarith
  -- valuations
  have huvdvd : u * v ∣ x * y := by
    rw [hxu, hyv]; exact ⟨g * g, by ring⟩
  have hxy0 : x * y ≠ 0 := by positivity
  have f2 : ((u*v).factorization 2 : ℝ) ≤ ((x*y).factorization 2 : ℝ) := by
    exact_mod_cast fact_le_of_dvd hxy0 huvdvd 2
  have f3 : ((u*v).factorization 3 : ℝ) ≤ ((x*y).factorization 3 : ℝ) := by
    exact_mod_cast fact_le_of_dvd hxy0 huvdvd 3
  -- radicals
  have r1 : radical (u*v) ≤ radical x * radical y := by
    have h1 : radical (u*v) ∣ radical (x*y) := radical_dvd_radical huvdvd hxy0
    have h2 : radical (x*y) ∣ radical x * radical y := radical_mul_dvd
    exact Nat.le_of_dvd (by positivity) (h1.trans h2)
  have ruv0 : 0 < radical (u*v) := Nat.pos_of_ne_zero radical_ne_zero
  have rx0 : 0 < radical x := Nat.pos_of_ne_zero radical_ne_zero
  have ry0 : 0 < radical y := Nat.pos_of_ne_zero radical_ne_zero
  have Lr : log ((radical (u*v) : ℕ):ℝ) ≤ log ((radical x : ℕ):ℝ) + log ((radical y : ℕ):ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have := log_nat_mono ruv0 r1
    push_cast at this ⊢; exact this
  have rd0 : 0 < radical d := Nat.pos_of_ne_zero radical_ne_zero
  have Ld : log ((radical d : ℕ):ℝ) ≤ log ((y - x : ℕ):ℝ) :=
    log_nat_mono rd0 ((Nat.radical_le_self_iff.mpr hd0.ne').trans hdle)
  have l2 : 0 ≤ log (2:ℝ) := by positivity
  have l3 : 0 ≤ log (3:ℝ) := by positivity
  have l6 : log (6:ℝ) = log 2 + log 3 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hmax, huvR] at hpr
  nlinarith [mul_le_mul_of_nonneg_right f2 l2, mul_le_mul_of_nonneg_right f3 l3]

end WindowPair

