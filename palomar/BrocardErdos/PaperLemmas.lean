module

public import Mathlib

@[expose] public section

/-!
# Lemmas 3.1 and 4.1 of "Resolving Brocard–Ramanujan and Erdős 393"

* `two_orientation` is Lemma 3.1. The height inequality (Proposition 2.1, Berish's Proposition 2,
  derived from `Cyclic.Global` in OpenAI's Beal development) is taken as the explicit
  hypothesis `HeightIneq`; nothing else is assumed.
* `cheb_form` is Lemma 4.1: the loss at small multiplicities in `a!` is an exact combination
  of Chebyshev sums.
-/

open Real Finset

noncomputable section

namespace Brocard

/-- The local weight `g(x, t)` of Proposition 2.1. -/
def g (x t : ℕ) : ℝ :=
  if 0 < x then min 0 ((x : ℝ) / 6 - 1)
  else if t < 3 then 0
  else if t < 5 then 0.40 * t
  else if t < 12 then 0.44 * t
  else 0.46 * t

/-- `G(X) = ∑_p g(v_p(X), v_p(X-1)) log p`. Primes not dividing `X(X-1)` contribute
`g 0 0 = 0`, so the sum may be taken over the prime factors of `|X|·|X-1|`. -/
def G (X : ℤ) : ℝ :=
  ∑ p ∈ (X.natAbs * (X - 1).natAbs).primeFactors,
    g (X.natAbs.factorization p) ((X - 1).natAbs.factorization p) * Real.log p

/-- `Δ(k) = 0.46 k - (g(k,0) + g(0,k))`. -/
def Δ (k : ℕ) : ℝ := 0.46 * k - (g k 0 + g 0 k)

/-- Proposition 2.1 (the one deep input), as a hypothesis. -/
def HeightIneq : Prop :=
  ∀ X : ℤ, X ≠ 0 → X ≠ 1 → 27 ≤ Real.log |(X : ℝ)| →
    G X ≤ (1 / 3) * Real.log |(X : ℝ)| + 5

lemma natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma log_eq_sum (n : ℕ) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

lemma coprime_factorization {m n p : ℕ} (h : Nat.Coprime m n) (hp : p.Prime) :
    m.factorization p = 0 ∨ n.factorization p = 0 := by
  by_contra hc
  push_neg at hc
  have h1 := Nat.dvd_of_factorization_pos hc.1
  have h2 := Nat.dvd_of_factorization_pos hc.2
  have h3 : p ∣ Nat.gcd m n := Nat.dvd_gcd h1 h2
  rw [h] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

lemma g_pair (a b : ℕ) (h : a = 0 ∨ b = 0) :
    g a b + g b a = 0.46 * ((a + b : ℕ) : ℝ) - Δ (a + b) := by
  rcases h with rfl | rfl
  all_goals simp [Δ]
  all_goals ring

/-- **Lemma 3.1** (two orientations). -/
theorem two_orientation (hP : HeightIneq) (X : ℤ)
    (h1 : 27 ≤ Real.log |(X : ℝ)|) (h2 : 27 ≤ Real.log |(X : ℝ) - 1|) :
    (19 / 150) * Real.log |(X : ℝ) * ((X : ℝ) - 1)| ≤
      10 + ∑ p ∈ (X * (X - 1)).natAbs.primeFactors,
        Δ ((X * (X - 1)).natAbs.factorization p) * Real.log p := by
  -- basic nonvanishing
  have hX0 : X ≠ 0 := by
    rintro rfl; simp at h1; linarith
  have hX1 : X ≠ 1 := by
    rintro rfl; simp at h2; linarith
  set a := X.natAbs with ha
  set b := (X - 1).natAbs with hb
  have ha0 : a ≠ 0 := Int.natAbs_ne_zero.mpr hX0
  have hb0 : b ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hX1)
  have hab : (X * (X - 1)).natAbs = a * b := Int.natAbs_mul _ _
  have hcop : Nat.Coprime a b := by
    have : IsCoprime X (X - 1) := ⟨1, -1, by ring⟩
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs] at this
    exact this
  -- the two applications of Proposition 2.1
  have hG1 := hP X hX0 hX1 h1
  have hX' : (1 - X) ≠ 0 := by intro h; apply hX1; linarith
  have hX'' : (1 - X) ≠ 1 := by intro h; apply hX0; linarith
  have hcast : ((1 - X : ℤ) : ℝ) = 1 - (X : ℝ) := by push_cast; ring
  have habs : |((1 - X : ℤ) : ℝ)| = |(X : ℝ) - 1| := by rw [hcast, abs_sub_comm]
  have hG2 := hP (1 - X) hX' hX'' (by rw [habs]; exact h2)
  rw [habs] at hG2
  -- rewrite G (1 - X) in terms of a and b
  have hna : (1 - X).natAbs = b := by
    rw [hb, show (1 - X) = -(X - 1) by ring, Int.natAbs_neg]
  have hnb : (1 - X - 1).natAbs = a := by
    rw [ha, show (1 - X - 1) = -X by ring, Int.natAbs_neg]
  have hGX : G X = ∑ p ∈ (a * b).primeFactors,
      g (a.factorization p) (b.factorization p) * Real.log p := rfl
  have hGX' : G (1 - X) = ∑ p ∈ (a * b).primeFactors,
      g (b.factorization p) (a.factorization p) * Real.log p := by
    unfold G; rw [hna, hnb, mul_comm b a]
  -- pointwise identity
  have hsum : G X + G (1 - X) = ∑ p ∈ (a * b).primeFactors,
      (0.46 * (((a * b).factorization p : ℕ) : ℝ) - Δ ((a * b).factorization p)) * Real.log p := by
    rw [hGX, hGX', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hf : (a * b).factorization p = a.factorization p + b.factorization p := by
      rw [Nat.factorization_mul ha0 hb0]; rfl
    rw [hf, ← add_mul, g_pair _ _ (coprime_factorization hcop hpp)]
  -- the logarithm of |X(X-1)|
  have hlog : Real.log |(X : ℝ) * ((X : ℝ) - 1)| = Real.log ((a * b : ℕ) : ℝ) := by
    have hca : (a : ℝ) = |(X : ℝ)| := natAbs_cast X
    have hcb : (b : ℝ) = |(X : ℝ) - 1| := by rw [hb, natAbs_cast]; push_cast; ring_nf
    rw [Nat.cast_mul, hca, hcb, abs_mul]
  have hlogsplit : Real.log |(X : ℝ)| + Real.log |(X : ℝ) - 1| =
      Real.log |(X : ℝ) * ((X : ℝ) - 1)| := by
    rw [abs_mul, Real.log_mul]
    · simpa using hX0
    · intro h; apply hX1
      have : (X : ℝ) = 1 := by
        have := abs_eq_zero.mp h; linarith
      exact_mod_cast this
  have hL := log_eq_sum (a * b)
  rw [hab]
  -- assemble
  have key : ∑ p ∈ (a * b).primeFactors,
      (0.46 * (((a * b).factorization p : ℕ) : ℝ) - Δ ((a * b).factorization p)) * Real.log p
      = 0.46 * Real.log ((a * b : ℕ) : ℝ) -
        ∑ p ∈ (a * b).primeFactors, Δ ((a * b).factorization p) * Real.log p := by
    rw [hL, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have := add_le_add hG1 hG2
  rw [hsum, key] at this
  rw [hlog] at hlogsplit ⊢
  linarith

/-- Chebyshev's function `θ(n) = ∑_{p ≤ n} log p`. -/
def θ (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p

lemma θ_eq (a n : ℕ) (hn : n ≤ a) :
    θ n = ∑ p ∈ (range (a + 1)).filter Nat.Prime, if p ≤ n then Real.log p else 0 := by
  unfold θ
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2⟩

lemma factorial_factorization_ge (a p : ℕ) (hp : p.Prime) (hpa : p ≤ a) :
    a / p ≤ (Nat.factorial a).factorization p := by
  have hb : Nat.log p a < Nat.log p a + 1 := Nat.lt_succ_self _
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (Nat.log p a + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have : 1 ≤ Nat.log p a := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpa)
    omega
  calc a / p = a / p ^ 1 := by rw [pow_one]
    _ ≤ ∑ i ∈ Ico 1 (Nat.log p a + 1), a / p ^ i :=
        Finset.single_le_sum (f := fun i => a / p ^ i) (fun _ _ => Nat.zero_le _) h1

lemma factorial_factorization_eq (a p : ℕ) (hp : p.Prime) (hsq : a < p ^ 2) :
    (Nat.factorial a).factorization p = a / p := by
  by_cases ha : a = 0
  · subst ha; simp
  have hb : Nat.log p a < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt ha).mpr hsq
  rw [Nat.factorization_factorial hp hb]
  simp

/-- **Lemma 4.1** (the loss as Chebyshev sums). -/
theorem cheb_form (a : ℕ) (ha : 144 < a) (h : ℕ → ℝ) (hh : ∀ j, 12 ≤ j → h j = 0) :
    ∑ p ∈ (range (a + 1)).filter Nat.Prime, h ((Nat.factorial a).factorization p) * Real.log p
      = ∑ j ∈ Icc 1 11, h j * (θ (a / j) - θ (a / (j + 1))) := by
  set P := (range (a + 1)).filter Nat.Prime
  have hθ : ∀ j ∈ Icc 1 11, θ (a / j) - θ (a / (j + 1)) =
      ∑ p ∈ P, ((if p ≤ a / j then Real.log p else 0) -
                (if p ≤ a / (j + 1) then Real.log p else 0)) := by
    intro j _
    rw [θ_eq a (a / j) (Nat.div_le_self _ _), θ_eq a (a / (j + 1)) (Nat.div_le_self _ _),
      ← Finset.sum_sub_distrib]
  have hR : ∑ j ∈ Icc 1 11, h j * (θ (a / j) - θ (a / (j + 1))) =
      ∑ j ∈ Icc 1 11, ∑ p ∈ P, h j * ((if p ≤ a / j then Real.log p else 0) -
                (if p ≤ a / (j + 1) then Real.log p else 0)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hθ j hj, Finset.mul_sum]
  rw [hR, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hpP
  simp only [P, mem_filter, mem_range] at hpP
  obtain ⟨hpa', hp⟩ := hpP
  have hpa : p ≤ a := by omega
  have hp0 : 0 < p := hp.pos
  set q := a / p with hq
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hp0).mpr (by simpa using hpa)
  -- p ≤ a/j ↔ j ≤ q
  have hiff : ∀ j, 0 < j → (p ≤ a / j ↔ j ≤ q) := by
    intro j hj
    rw [Nat.le_div_iff_mul_le hj, hq, Nat.le_div_iff_mul_le hp0, mul_comm]
  have hterm : ∀ j ∈ Icc 1 11, h j * ((if p ≤ a / j then Real.log p else 0) -
      (if p ≤ a / (j + 1) then Real.log p else 0)) =
      if q = j then h j * Real.log p else 0 := by
    intro j hj
    simp only [mem_Icc] at hj
    simp only [hiff j (by omega), hiff (j + 1) (by omega)]
    by_cases h1 : q = j
    · subst h1; simp
    · rw [if_neg h1]
      by_cases h2 : j ≤ q
      · have h3 : j + 1 ≤ q := by omega
        simp [h2, h3]
      · have h3 : ¬ j + 1 ≤ q := by omega
        simp [h2, h3]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hq12 : 12 ≤ q
  · -- large multiplicity: both sides vanish
    have hv : 12 ≤ (Nat.factorial a).factorization p :=
      le_trans hq12 (factorial_factorization_ge a p hp hpa)
    have : q ∉ Icc 1 11 := by simp only [mem_Icc]; omega
    rw [if_neg this, hh _ hv, zero_mul]
  · -- p > a/12, hence p^2 > a and v_p(a!) = ⌊a/p⌋
    have h12 : a < 12 * p := by
      have : q < 12 := by omega
      have := (Nat.div_lt_iff_lt_mul hp0).mp this
      linarith
    have hp12 : 12 < p := by omega
    have hsq : a < p ^ 2 := by nlinarith
    have : q ∈ Icc 1 11 := by simp only [mem_Icc]; omega
    rw [if_pos this, factorial_factorization_eq a p hp hsq]

end Brocard
