module

public import BrocardErdos.WindowPair
public import BrocardErdos.RadSum

@[expose] public section

/-!
# Theorem K, step 4: summing the pair bound along a window

List the elements of a window `S ⊆ [a, a+K]` in increasing order `f 0 < f 1 < ⋯`, apply
`WindowPair.pair_bound` to every neighbouring pair `(f i, f (i+1))`, and add.
-/

open Real Finset OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard.Three
open BrocardErdos.PairHeight OAI.NumberTheory.Beal.Cyclic.Brocard OAI.NumberTheory.Beal UniqueFactorizationMonoid

namespace WindowCore

noncomputable def enum (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma enum_mem (S : Finset ℕ) {i : ℕ} (h : i < S.card) : enum S i ∈ S := by
  simp only [enum, dif_pos h]; exact S.orderEmbOfFin_mem rfl _

lemma enum_lt (S : Finset ℕ) {i : ℕ} (h : i + 1 < S.card) : enum S i < enum S (i + 1) := by
  have h' : i < S.card := by omega
  simp only [enum, dif_pos h, dif_pos h']
  exact (S.orderEmbOfFin rfl).strictMono (by rw [Fin.lt_def]; simp)

lemma sum_enum (S : Finset ℕ) (φ : ℕ → ℝ) :
    ∑ x ∈ S, φ x = ∑ i ∈ range S.card, φ (enum S i) := by
  have h1 : ∑ x ∈ S, φ x = ∑ i : Fin S.card, φ (S.orderEmbOfFin rfl i) := by
    conv_lhs => rw [← S.image_orderEmbOfFin_univ rfl]
    rw [Finset.sum_image (fun i _ j _ h => (S.orderEmbOfFin rfl).injective h)]
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => φ (enum S i))]
  apply Finset.sum_congr rfl; intro i _; simp [enum, i.isLt]

lemma chain (g : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ range (s + 1), (g i + g (i + 1)) = 2 * ∑ i ∈ range (s + 2), g i - g 0 - g (s + 1) := by
  rw [Finset.sum_add_distrib]
  have h1 := Finset.sum_range_succ g (s + 1)
  have h2 := Finset.sum_range_succ' g (s + 1)
  linarith

lemma chain_snd (g : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ range (s + 1), g (i + 1) = ∑ i ∈ range (s + 2), g i - g 0 := by
  have h2 := Finset.sum_range_succ' g (s + 1)
  linarith

lemma val_sum (S : Finset ℕ) (n p : ℕ) (hp : p.Prime) (hprod : ∏ x ∈ S, x = n.factorial) :
    ∑ x ∈ S, ((x.factorization p : ℕ) : ℝ) ≤ n := by
  have h0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h; rw [h] at hx
    have : ∏ x ∈ S, x = 0 := Finset.prod_eq_zero_iff.mpr ⟨0, hx, rfl⟩
    rw [hprod] at this; exact Nat.factorial_ne_zero n this
  have h1 : (∏ x ∈ S, x).factorization p = ∑ x ∈ S, x.factorization p := by
    rw [Nat.factorization_prod h0]; simp [Finsupp.finsetSum_apply]
  have h2 : (n.factorial).factorization p ≤ n := by
    have := Nat.factorization_factorial_le_div_pred hp n
    have h3 : n / (p - 1) ≤ n := Nat.div_le_self _ _
    omega
  rw [hprod] at h1
  have h4 : ∑ x ∈ S, x.factorization p ≤ n := h1 ▸ h2
  exact_mod_cast h4

theorem high_core (hg : Global Shape.Local) (n a K : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + K) (ha : 1 ≤ a) (hKa : K ≤ a) (hKn : K + 1 ≤ n)
    (hcard : 2 ≤ S.card) (hprod : ∏ x ∈ S, x = n.factorial)
    (hbig : ∀ x ∈ S, ∀ y ∈ S, x < y → 30 ≤ log ((y / Nat.gcd x y : ℕ) : ℝ)) :
    0.1306 * log (n.factorial : ℝ) ≤ 0.33
      + ((S.card : ℝ) - 1) * (2.262 * log n + 6 * log 6 + 4.666)
      + 0.928 * n * log 6 + 2.928 * (n * log 4 * (2 + log (S.card : ℝ))) := by
  obtain ⟨s, hs⟩ : ∃ s, S.card = s + 2 := ⟨S.card - 2, by omega⟩
  set f := enum S
  have fmem : ∀ i, i < s + 2 → f i ∈ S := fun i h => enum_mem S (by omega)
  have fpos : ∀ i, i < s + 2 → 0 < f i := fun i h => by have := (hS _ (fmem i h)).1; omega
  have flt : ∀ i, i < s + 1 → f i < f (i + 1) := fun i h => enum_lt S (by omega)
  -- the logs
  set L : ℕ → ℝ := fun i => log (f i : ℝ)
  set R : ℕ → ℝ := fun i => log ((radical (f i) : ℕ) : ℝ)
  set V2 : ℕ → ℝ := fun i => ((f i).factorization 2 : ℝ)
  set V3 : ℕ → ℝ := fun i => ((f i).factorization 3 : ℝ)
  have hM : log (n.factorial : ℝ) = ∑ i ∈ range (s + 2), L i := by
    rw [← hprod, Nat.cast_prod, Real.log_prod]
    · rw [sum_enum S (fun x => log (x:ℝ)), hs]
    · intro x hx; have := (hS x hx).1; exact_mod_cast (show x ≠ 0 by omega)
  have Rnn : ∀ i, 0 ≤ R i := fun i => log_natCast_nonneg _
  have V2nn : ∀ i, 0 ≤ V2 i := fun i => by positivity
  have V3nn : ∀ i, 0 ≤ V3 i := fun i => by positivity
  set c : ℝ := 2.262 * log n + 6 * log 6 + 4.666 with hc
  set k2 : ℝ := 0.464 * log 2 with hk2
  set k3 : ℝ := 0.464 * log 3 with hk3
  -- per-pair inequality, written term by term
  have per : ∀ i ∈ range (s + 1),
      0.464 * L i + 0.464 * L (i + 1) ≤ (2/3) * L (i + 1) + c + k2 * V2 i + k2 * V2 (i + 1)
        + k3 * V3 i + k3 * V3 (i + 1) + 1.464 * R i + 1.464 * R (i + 1) := by
    intro i hi
    rw [mem_range] at hi
    have hx := fpos i (by omega)
    have hxy := flt i hi
    have hb := WindowPair.pair_bound hg hx hxy (hbig _ (fmem i (by omega)) _ (fmem (i+1) (by omega)) hxy)
    have hgap : log (((f (i+1)) - f i : ℕ) : ℝ) ≤ log n := by
      have h1 := (hS _ (fmem (i+1) (by omega))).2
      have h2 := (hS _ (fmem i (by omega))).1
      exact WindowPair.log_nat_mono (by omega) (by omega)
    have hgap0 : 0 ≤ log (((f (i+1)) - f i : ℕ) : ℝ) := log_natCast_nonneg _
    have hy := fpos (i+1) (by omega)
    have e2 : ((f i * f (i+1)).factorization 2 : ℝ) = V2 i + V2 (i + 1) := by
      simp only [V2]; rw [Nat.factorization_mul (by omega) (by omega)]; simp
    have e3 : ((f i * f (i+1)).factorization 3 : ℝ) = V3 i + V3 (i + 1) := by
      simp only [V3]; rw [Nat.factorization_mul (by omega) (by omega)]; simp
    rw [e2, e3] at hb
    simp only [L, R, c, k2, k3] at hb ⊢
    nlinarith
  have hsum := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul] at hsum
  -- partial sums
  have pL1 : ∑ i ∈ range (s + 2), L i = ∑ i ∈ range (s + 1), L i + L (s + 1) :=
    Finset.sum_range_succ L (s + 1)
  have pL2 : ∑ i ∈ range (s + 2), L i = ∑ i ∈ range (s + 1), L (i + 1) + L 0 :=
    Finset.sum_range_succ' L (s + 1)
  have mono_sum : ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i) →
      ∑ i ∈ range (s + 1), g i ≤ ∑ i ∈ range (s + 2), g i ∧
      ∑ i ∈ range (s + 1), g (i + 1) ≤ ∑ i ∈ range (s + 2), g i := by
    intro g hg0
    constructor
    · rw [Finset.sum_range_succ g (s + 1)]; linarith [hg0 (s + 1)]
    · rw [Finset.sum_range_succ' g (s + 1)]; linarith [hg0 0]
  have mR := mono_sum R Rnn
  have mV2 := mono_sum V2 V2nn
  have mV3 := mono_sum V3 V3nn
  -- the global inputs
  have hV2 : ∑ i ∈ range (s + 2), V2 i ≤ n := by
    have := WindowCore.val_sum S n 2 Nat.prime_two hprod
    rwa [sum_enum S (fun x => ((x.factorization 2 : ℕ) : ℝ)), hs] at this
  have hV3 : ∑ i ∈ range (s + 2), V3 i ≤ n := by
    have := WindowCore.val_sum S n 3 Nat.prime_three hprod
    rwa [sum_enum S (fun x => ((x.factorization 3 : ℕ) : ℝ)), hs] at this
  have hR : ∑ i ∈ range (s + 2), R i ≤ n * log 4 * (2 + log ((s + 2 : ℕ) : ℝ)) := by
    have := RadSum.rad_sum_bound n a K S hS ha hKn hprod
    rwa [sum_enum S (fun x => log ((radical x : ℕ) : ℝ)), hs] at this
  -- endpoints
  have mono : ∀ j, j ≤ s + 1 → f 0 ≤ f j := by
    intro j
    induction j with
    | zero => intro _; exact le_refl _
    | succ j ih => intro hj; exact (ih (by omega)).trans (flt j (by omega)).le
  have hL0s : L (s + 1) ≤ L 0 + log 2 := by
    simp only [L]
    have h1 := (hS _ (fmem (s+1) (by omega))).2
    have h2 := (hS _ (fmem 0 (by omega))).1
    have hf0R : (0:ℝ) < f 0 := by exact_mod_cast fpos 0 (by omega)
    have hf1R : (0:ℝ) < f (s+1) := by exact_mod_cast fpos (s+1) (by omega)
    have hle : (f (s+1) : ℝ) ≤ 2 * f 0 := by exact_mod_cast (show f (s+1) ≤ 2 * f 0 by omega)
    have k1 : log (f (s+1) : ℝ) ≤ log (2 * (f 0 : ℝ)) := Real.log_le_log hf1R hle
    have k2' : log (2 * (f 0 : ℝ)) = log 2 + log (f 0 : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hf0R)
    linarith
  have hL0 : 2 * L 0 ≤ ∑ i ∈ range (s + 2), L i := by
    have hmono : L 0 ≤ L (s + 1) := by
      simp only [L]
      apply Real.log_le_log (by have := fpos 0 (by omega); positivity)
      exact_mod_cast mono (s + 1) le_rfl
    have hnn : ∀ i ∈ range (s + 2), 0 ≤ L i := fun i _ => by
      simp only [L]; exact log_natCast_nonneg _
    have hsplit : L 0 + L (s + 1) ≤ ∑ i ∈ range (s + 2), L i := by
      have h01 : ({0, s + 1} : Finset ℕ) ⊆ range (s + 2) := by
        intro i hi; simp at hi; simp; omega
      have := Finset.sum_le_sum_of_subset_of_nonneg h01 (fun i hi _ => hnn i hi)
      rwa [Finset.sum_pair (by omega)] at this
    linarith
  have hcardR : ((S.card : ℝ) - 1) = (s + 1 : ℝ) := by rw [hs]; push_cast; ring
  rw [hcardR, hs, hM]
  have l2 : 0 ≤ log (2:ℝ) := by positivity
  have l3 : 0 ≤ log (3:ℝ) := by positivity
  have l6 : log (6:ℝ) = log 2 + log 3 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l2u : log (2:ℝ) ≤ 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have k2nn : 0 ≤ k2 := by positivity
  have k3nn : 0 ≤ k3 := by positivity
  -- collect
  have A2 : k2 * ∑ i ∈ range (s + 1), V2 i + k2 * ∑ i ∈ range (s + 1), V2 (i + 1) ≤ 2 * k2 * n := by
    have := mul_le_mul_of_nonneg_left (mV2.1.trans hV2) k2nn
    have := mul_le_mul_of_nonneg_left (mV2.2.trans hV2) k2nn
    linarith
  have A3 : k3 * ∑ i ∈ range (s + 1), V3 i + k3 * ∑ i ∈ range (s + 1), V3 (i + 1) ≤ 2 * k3 * n := by
    have := mul_le_mul_of_nonneg_left (mV3.1.trans hV3) k3nn
    have := mul_le_mul_of_nonneg_left (mV3.2.trans hV3) k3nn
    linarith
  have AR : 1.464 * ∑ i ∈ range (s + 1), R i + 1.464 * ∑ i ∈ range (s + 1), R (i + 1)
      ≤ 2.928 * (n * log 4 * (2 + log ((s + 2 : ℕ) : ℝ))) := by
    have := mR.1.trans hR; have := mR.2.trans hR; linarith
  simp only [← Finset.mul_sum] at hsum
  have k2v : k2 = 0.464 * log 2 := rfl
  have k3v : k3 = 0.464 * log 3 := rfl
  have E : 2 * k2 * n + 2 * k3 * n = 0.928 * n * log 6 := by rw [k2v, k3v, l6]; ring
  push_cast at hsum
  have L0nn : 0 ≤ L 0 := by simp only [L]; exact log_natCast_nonneg _
  have Tnn : 0 ≤ ∑ i ∈ range (s + 2), L i := by linarith
  linarith [pL1, pL2, A2, A3, AR, hL0s, hL0, E, l2u]

end WindowCore

