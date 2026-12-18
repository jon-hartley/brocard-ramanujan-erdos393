module

public import BrocardErdos.Height3
public import BrocardErdos.PrimeSumMono
public import Mathlib.RingTheory.Radical.NatInt

@[expose] public section

/-!
# Theorems J and K, step 1: the refined pointwise bound

For a prime `p ≠ 2, 3`, the two orientations of `contribution3` together are at least
`0.464·v_p(AJ) − 1.464·[p ∣ AJ] − (4/3)·[p ∣ C]`, provided `A` and `J` are coprime.
This replaces the flat cost `3·[p ≤ n]` of `FnInfinity.lowF`, which is too coarse for a
linear lower bound on `f(n)`.
-/

open Real OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard.Three
open BrocardErdos.PairHeight OAI.NumberTheory.Beal.Cyclic.Brocard OAI.NumberTheory.Beal UniqueFactorizationMonoid

namespace PairRefined

lemma gain_sum (p : Nat.Primes) (hp3 : p.val ≠ 3) (k : ℕ) :
    0.464 * (k:ℝ) - 1.464 * (if k = 0 then 0 else 1) ≤ pgain p true k + pgain p false k := by
  unfold pgain pairSlope
  rcases Nat.lt_trichotomy k 1 with hk | rfl | hk
  · have : k = 0 := by omega
    subst this; simp
  · norm_num
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
    simp only [h0, h1, hp3, ite_false, ite_true, Bool.false_eq_true]
    nlinarith

lemma costC_ge' (k : ℕ) : -(2/3 : ℝ) * (if k = 0 then 0 else 1) ≤ costC k := by
  unfold costC
  split_ifs with h
  · simp
  · have : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    simp only [mul_one]
    apply le_min <;> linarith

theorem pointwise (A J C : ℕ) (hAJ : A.Coprime J) (hA : 0 < A) (hJ : 0 < J)
    (p : Nat.Primes) (h2 : p.val ≠ 2) (h3 : p.val ≠ 3) :
    0.464 * ((A*J).factorization p.val : ℝ)
      - 1.464 * (if (A*J).factorization p.val = 0 then 0 else 1)
      - (4/3) * (if C.factorization p.val = 0 then 0 else 1)
      ≤ contribution3 A J C p + contribution3 J A C p := by
  have hfac : (A*J).factorization p.val = A.factorization p.val + J.factorization p.val := by
    rw [Nat.factorization_mul hA.ne' hJ.ne']; rfl
  -- coprime: one of the two valuations is zero
  have hz : A.factorization p.val = 0 ∨ J.factorization p.val = 0 := by
    by_contra hc
    push Not at hc
    have hpa : p.val ∣ A := Nat.dvd_of_factorization_pos hc.1
    have hpj : p.val ∣ J := Nat.dvd_of_factorization_pos hc.2
    have h1 : p.val ∣ 1 := by
      have := Nat.dvd_gcd hpa hpj
      rwa [hAJ.gcd_eq_one] at this
    exact p.property.one_lt.ne' (Nat.dvd_one.mp h1)
  unfold contribution3
  simp only [h2, h3, or_self, ite_false]
  have gA := gain_sum p h3 (A.factorization p.val)
  have gJ := gain_sum p h3 (J.factorization p.val)
  have cC := costC_ge' (C.factorization p.val)
  rw [hfac]
  have g0 : ∀ s, pgain p s 0 = 0 := by intro s; simp [pgain]
  rcases hz with hz | hz
  · rw [hz, g0, g0, zero_add]
    by_cases hk : J.factorization p.val = 0 <;> by_cases hc : C.factorization p.val = 0 <;>
      simp only [hk, hc, ite_true, ite_false] at gJ cC ⊢ <;> linarith
  · rw [hz, g0, g0, add_zero]
    by_cases hk : A.factorization p.val = 0 <;> by_cases hc : C.factorization p.val = 0 <;>
      simp only [hk, hc, ite_true, ite_false] at gA cC ⊢ <;> linarith


lemma rad_fact (N : ℕ) (hN : N ≠ 0) (p : Nat.Primes) :
    ((radical N).factorization p.val : ℝ) = if (N.factorization p.val) = 0 then 0 else 1 := by
  have hpp : (p.val).Prime := p.property
  have hR : radical N ≠ 0 := radical_ne_zero
  have hpf : (radical N).primeFactors = N.primeFactors := Nat.primeFactors_radical N
  have iffN : p.val ∣ N ↔ N.factorization p.val ≠ 0 := by
    constructor
    · intro hd; exact (hpp.factorization_pos_of_dvd hN hd).ne'
    · intro h; exact Nat.dvd_of_factorization_pos h
  have iffR : p.val ∣ radical N ↔ p.val ∣ N := by
    constructor
    · intro hd
      have : p.val ∈ (radical N).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hd, hR⟩
      rw [hpf] at this; exact (Nat.mem_primeFactors.mp this).2.1
    · intro hd
      have : p.val ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hd, hN⟩
      rw [← hpf] at this; exact (Nat.mem_primeFactors.mp this).2.1
  by_cases h : N.factorization p.val = 0
  · rw [if_pos h]
    have : ¬ p.val ∣ radical N := fun hd => (iffN.mp (iffR.mp hd)) h
    rw [Nat.factorization_eq_zero_of_not_dvd this]; simp
  · rw [if_neg h]
    have hd : p.val ∣ radical N := iffR.mpr (iffN.mpr h)
    have h1 : 1 ≤ (radical N).factorization p.val := hpp.factorization_pos_of_dvd hR hd
    have h2 := (squarefree_radical (a := N)).natFactorization_le_one p.val
    have : (radical N).factorization p.val = 1 := le_antisymm h2 h1
    simp [this]


/-- The refined pointwise lower bound for the two orientations. -/
noncomputable def lowR (u v d : ℕ) (p : Nat.Primes) : ℝ :=
  0.464 * ((u*v).factorization p.val : ℝ)
    - (0.464 * ((u*v).factorization 2 : ℝ) + 6) * (if p.val = 2 then 1 else 0)
    - (0.464 * ((u*v).factorization 3 : ℝ) + 6) * (if p.val = 3 then 1 else 0)
    - 1.464 * ((radical (u*v)).factorization p.val : ℝ)
    - (4/3) * ((radical d).factorization p.val : ℝ)

lemma hasLowR (u v d : ℕ) : HasPrimeSum (lowR u v d)
    (0.464 * log ((u*v : ℕ) : ℝ) - (0.464 * ((u*v).factorization 2 : ℝ) + 6) * log 2
      - (0.464 * ((u*v).factorization 3 : ℝ) + 6) * log 3
      - 1.464 * log ((radical (u*v) : ℕ) : ℝ) - (4/3) * log ((radical d : ℕ) : ℝ)) := by
  have h := (((((HasPrimeSum.factorization (u*v)).const_mul 0.464).sub
    (HasPrimeSum.two.const_mul (0.464 * ((u*v).factorization 2 : ℝ) + 6))).sub
    (HasPrimeSum.three.const_mul (0.464 * ((u*v).factorization 3 : ℝ) + 6))).sub
    ((HasPrimeSum.factorization (radical (u*v))).const_mul 1.464)).sub
    ((HasPrimeSum.factorization (radical d)).const_mul (4/3))
  exact h.congr (fun p => by simp [lowR])

lemma pointwiseR {u v d : ℕ} (h : PrimitiveSum u v d) (p : Nat.Primes) :
    lowR u v d p ≤ contribution3 u v d p + contribution3 v u d p := by
  have hu := h.a_pos.ne'
  have hv := h.b_pos.ne'
  have huv : u*v ≠ 0 := mul_ne_zero hu hv
  have r1 : (0:ℝ) ≤ ((radical (u*v)).factorization p.val : ℝ) := by positivity
  have r2 : (0:ℝ) ≤ ((radical d).factorization p.val : ℝ) := by positivity
  by_cases p23 : p.val = 2 ∨ p.val = 3
  · simp only [contribution3, if_pos p23]
    rcases p23 with p2 | p3
    · simp only [lowR, p2, if_true, if_neg (show (2:ℕ) ≠ 3 by norm_num)]
      nlinarith
    · simp only [lowR, p3, if_true, if_neg (show (3:ℕ) ≠ 2 by norm_num)]
      nlinarith
  push Not at p23
  have pw := pointwise u v d h.ab h.a_pos h.b_pos p p23.1 p23.2
  have e1 := rad_fact (u*v) huv p
  have e2 := rad_fact d h.c_pos.ne' p
  simp only [lowR, if_neg p23.1, if_neg p23.2, mul_zero, sub_zero]
  rw [e1, e2]
  linarith

/-- **Refined pair bound.** Both orientations of `height3`, compared prime by prime with `lowR`. -/
theorem pair_refined (hg : Global Shape.Local) {u v d : ℕ} (h : PrimitiveSum u v d)
    (hvd : v = u + d) :
    0.464 * log ((u*v : ℕ) : ℝ) - (0.464 * ((u*v).factorization 2 : ℝ) + 6) * log 2
      - (0.464 * ((u*v).factorization 3 : ℝ) + 6) * log 3
      - 1.464 * log ((radical (u*v) : ℕ) : ℝ) - (4/3) * log ((radical d : ℕ) : ℝ)
      ≤ 2 * (max (log v / 3) 10 + 2.333) := by
  have h2 : PrimitiveSum v u d :=
    ⟨h.b_pos, h.a_pos, h.c_pos, h.ab.symm, h.ac, h.bc, Or.inl hvd⟩
  have hb1 := height3 hg h
  have hb2 := height3 hg h2
  have hH1 : logHt u v d = log v := by
    rw [logHt, max_eq_left (show d ≤ v by omega), max_eq_right (show u ≤ v by omega)]
  have hH2 : logHt v u d = log v := by
    rw [logHt, max_eq_left (show (max u d) ≤ v from max_le (by omega) (by omega))]
  rw [hH1] at hb1; rw [hH2] at hb2
  have hf1 : HasPrimeSum (contribution3 u v d) (primeSum (contribution3 u v d)) :=
    ⟨finite_contribution3 u v d h.a_pos h.b_pos h.c_pos, rfl⟩
  have hf2 : HasPrimeSum (contribution3 v u d) (primeSum (contribution3 v u d)) :=
    ⟨finite_contribution3 v u d h.b_pos h.a_pos h.c_pos, rfl⟩
  have hc := primeSum_le (hasLowR u v d) (hf1.add hf2) (pointwiseR h)
  linarith

end PairRefined

