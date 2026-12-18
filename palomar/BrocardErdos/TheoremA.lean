module

public import BrocardErdos.FactorPairs
public import BrocardErdos.EndpointBC
public import BrocardErdos.ScanAData.All

@[expose] public section

/-!
# Theorem A (Brocard–Ramanujan): `n! + 1 = m²` only for `n = 4, 5, 7`

For `n ≥ 8`, `n! + 1 = m²` forces `m = 2u + 1` with `4 u (u+1) = n!`. The consecutive pair
`(u, u+1)` satisfies the hypotheses of `pair_bound_gen`, whose bound fails for `n ≥ 10^6`
(`endpointA`); the scan `ScanA.finite` covers `8 ≤ n < 10^6`; and `n < 8` is a direct search.
-/

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard.Pairs
open BrocardErdos.PairHeight

namespace TheoremA

/-- The pair cut out of `n! = 4 u (u+1)`. -/
theorem costsA {n u : ℕ} (hn : 8 ≤ n) (hu : 0 < u) (hf : n.factorial = 4 * (u * (u + 1))) :
    Costs n u (u + 1) := by
  intro p
  have hsum : u.factorization p.val + (u + 1).factorization p.val + (4:ℕ).factorization p.val =
      n.factorial.factorization p.val := by
    rw [hf, Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_mul hu.ne' (by omega)]
    simp only [Finsupp.add_apply]; ring
  have h4 : (4:ℕ).factorization p.val = if p.val = 2 then 2 else 0 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.Prime.factorization Nat.prime_two]
    by_cases hp : p.val = 2
    · simp [hp]
    · simp [Finsupp.single_apply, Ne.symm hp, hp]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hpos : 0 < n.factorial.factorization p.val := by omega
    exact (Nat.Prime.dvd_factorial p.property).mp (Nat.dvd_of_factorization_pos hpos.ne')
  · by_cases hp : p.val = 2
    · -- `v₂(n!) ≥ 7` for `n ≥ 8`, so `v₂(u(u+1)) ≥ 5`
      have h7 : 4 ≤ n.factorial.factorization 2 :=
        le_val_factorial Nat.prime_two (by omega)
      rw [h4, if_pos hp] at hsum
      rw [hp] at hsum hk
      omega
    · rw [h4, if_neg hp] at hsum
      omega

theorem smallA {n u : ℕ} (hn : 15 ≤ n) (hu : 0 < u) (hf : n.factorial = 4 * (u * (u + 1))) :
    1 ≤ u.factorization 2 + (u + 1).factorization 2 ∧
    5 ≤ u.factorization 3 + (u + 1).factorization 3 := by
  have e : ∀ q, u.factorization q + (u + 1).factorization q + (4:ℕ).factorization q =
      n.factorial.factorization q := by
    intro q
    rw [hf, Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_mul hu.ne' (by omega)]
    simp only [Finsupp.add_apply]; ring
  have e2 := e 2
  have e3 := e 3
  have f42 : (4:ℕ).factorization 2 = 2 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have f43 : (4:ℕ).factorization 3 = 0 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have v2 : 3 ≤ n.factorial.factorization 2 := le_val_factorial Nat.prime_two (by omega)
  have v3 : 5 ≤ n.factorial.factorization 3 := le_val_factorial Nat.prime_three (by omega)
  omega

/-- The pair bound for `n! = 4 u (u+1)`. -/
theorem boundA {n u : ℕ} (hn : 15 ≤ n) (hu : 0 < u) (hf : n.factorial = 4 * (u * (u + 1))) :
    0.464 * (log u + log ((u+1:ℕ):ℝ)) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 ≤
      2 * max (log ((u+1:ℕ):ℝ) / 3) 10 + 4.666 := by
  obtain ⟨two, three⟩ := smallA hn hu hf
  have hmain := pair_bound_gen beal_global (primitiveB hu) (costsA (by omega) hu hf) two three
  have hht : logHt u (u + 1) 1 = log ((u+1:ℕ):ℝ) := by
    unfold logHt; rw [max_eq_left (by omega : 1 ≤ u + 1), max_eq_right (by omega : u ≤ u + 1)]
  rwa [hht] at hmain

/-- The pair bound fails for `n ≥ 10^6`. -/
theorem endpointA {n u : ℕ} (hn : 1000000 ≤ n) (hu : 0 < u)
    (hf : n.factorial = 4 * (u * (u + 1))) :
    2 * max (log ((u+1:ℕ):ℝ) / 3) 10 + 4.666 <
      0.464 * (log u + log ((u+1:ℕ):ℝ)) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 := by
  obtain ⟨l2, l3, l6, -⟩ := EndpointBC.consts
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : (13.8 : ℝ) ≤ log n := l6.trans (Real.log_le_log (by norm_num) hnR)
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hv0 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
  set M := log (n.factorial : ℝ)
  have hM : log u + log ((u + 1 : ℕ) : ℝ) = M - log 4 := by
    rw [← Real.log_mul hu0.ne' hv0.ne', eq_sub_iff_add_eq, ← Real.log_mul (by positivity) (by norm_num)]
    congr 1; rw [hf]; push_cast; ring
  have hv : log ((u + 1 : ℕ) : ℝ) ≤ log u + log 2 := by
    rw [← Real.log_mul hu0.ne' (by norm_num)]
    exact Real.log_le_log hv0 (by push_cast; linarith)
  have hMn : (n : ℝ) * log n - n ≤ M := EndpointBC.log_factorial_lower n
  have hMn' : 12.8 * (n : ℝ) ≤ M := by nlinarith
  have hP := EndpointBC.log_primorial_le n
  have hC := EndpointBC.log_central_le n
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hs := EndpointBC.log_succ_le (show (1 : ℝ) ≤ n by linarith)
  have hln : log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hmax : max (log ((u + 1 : ℕ) : ℝ) / 3) 10 ≤ log ((u + 1 : ℕ) : ℝ) / 3 + 10 := by
    have : 0 ≤ log ((u + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
    exact max_le (by linarith) (by linarith)
  have hl3 : 0 ≤ log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hu1 : 0 ≤ log (u : ℝ) := Real.log_nonneg huR
  rw [hM]
  nlinarith [hlogn, hv, hM, hMn', hP, hC, h4, hs, hln, hmax]

/-- `n < 8`: the only solutions are `n = 4, 5, 7` (then `m ≤ 71`). -/
theorem smallCases : ∀ n : Fin 8, ∀ m : Fin 72,
    n.val.factorial + 1 = m.val ^ 2 → n.val = 4 ∨ n.val = 5 ∨ n.val = 7 := by
  decide +kernel

/-- **Theorem A** (Brocard–Ramanujan). -/
theorem erdos_398 (n : ℕ) : (∃ m, n.factorial + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · have hfac : n.factorial ≤ (7 : ℕ).factorial := Nat.factorial_le (by omega)
      have h7 : (7 : ℕ).factorial = 5040 := by decide
      have hm72 : m < 72 := by
        by_contra hc
        have : 72 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      exact smallCases ⟨n, h8⟩ ⟨m, hm72⟩ hm
    rcases Nat.lt_or_ge n 1000000 with hsmall | hbig
    · exact absurd hm (ScanA.finite n h8 hsmall m)
    -- `m` is odd: `n! + 1` is odd
    exfalso
    have heven : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    obtain ⟨u, rfl⟩ : ∃ u, m = 2 * u + 1 := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso
        have : 2 ∣ m ^ 2 := ⟨2 * r * r, by rw [hr]; ring⟩
        omega
      · exact ⟨r, hr⟩
    have hf : n.factorial = 4 * (u * (u + 1)) := by nlinarith
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · have := Nat.factorial_pos n; simp at hf; omega
      · exact h
    exact absurd (boundA (by omega) hu hf) (not_le.mpr (endpointA hbig hu hf))
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

end TheoremA

export TheoremA (erdos_398)
