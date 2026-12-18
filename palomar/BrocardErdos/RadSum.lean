module

public import Mathlib

@[expose] public section

/-!
# Theorem K, step 3: the radical sum over a short window

If `S` is a set of `t` integers in `[a, a+K]` with `K + 1 ≤ n` and `∏ S = n!`, then
`∑_{x ∈ S} log rad(x) ≤ n · log 4 · (2 + log t)`.
A prime `p` divides at most `min(t, n/p + 1)` elements of `S`; summing over `p` gives
`∑_{j < t} θ(n/j)`, and `θ(m) ≤ m log 4` with the harmonic bound finishes.
-/

open Finset Real UniqueFactorizationMonoid

namespace RadSum

lemma div_add_le (A B p : ℕ) (hp : 0 < p) : (A + B) / p ≤ A / p + B / p + 1 := by
  have h1 := Nat.lt_mul_div_succ A hp
  have h2 := Nat.lt_mul_div_succ B hp
  have : (A + B) / p < A / p + B / p + 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  omega

lemma count_mult (p a K : ℕ) (hp : 0 < p) (S : Finset ℕ) (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + K)
    (ha : 1 ≤ a) : #(S.filter (p ∣ ·)) ≤ (K + 1) / p + 1 := by
  have hsub : S.filter (p ∣ ·) ⊆ (Ioc (a-1) (a+K)).filter (p ∣ ·) := by
    intro x hx; simp only [mem_filter, mem_Ioc] at hx ⊢; have := hS x hx.1; omega
  have hsplit : (Ioc 0 (a+K)).filter (p ∣ ·)
      = (Ioc 0 (a-1)).filter (p ∣ ·) ∪ (Ioc (a-1) (a+K)).filter (p ∣ ·) := by
    ext x; simp only [mem_filter, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint ((Ioc 0 (a-1)).filter (p ∣ ·)) ((Ioc (a-1) (a+K)).filter (p ∣ ·)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega
  have hc := congrArg Finset.card hsplit
  rw [card_union_of_disjoint hdisj, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hc
  have h3 : (a + K) / p ≤ (a - 1) / p + (K + 1) / p + 1 := by
    have := div_add_le (a - 1) (K + 1) p hp
    rwa [show a - 1 + (K + 1) = a + K by omega] at this
  calc #(S.filter (p ∣ ·)) ≤ #((Ioc (a-1) (a+K)).filter (p ∣ ·)) := card_le_card hsub
    _ ≤ (K + 1) / p + 1 := by omega

lemma theta_le (m : ℕ) : ∑ p ∈ Nat.primesBelow (m + 1), log (p:ℝ) ≤ m * log 4 := by
  have hprim : (primorial m : ℝ) ≤ (4:ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
  have heq : log (primorial m : ℝ) = ∑ p ∈ Nat.primesBelow (m + 1), log (p:ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    · rfl
    · intro p hp; have := (Finset.mem_filter.mp hp).2; exact_mod_cast this.ne_zero
  have hpos : (0:ℝ) < primorial m := by exact_mod_cast primorial_pos m
  rw [← heq]
  calc log (primorial m : ℝ) ≤ log ((4:ℝ) ^ m) := Real.log_le_log hpos hprim
    _ = m * log 4 := by rw [Real.log_pow]

lemma log_radical_eq (x : ℕ) :
    log ((radical x : ℕ) : ℝ) = ∑ p ∈ x.primeFactors, log (p:ℝ) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
  intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma filter_range_le (t m : ℕ) : #((range t).filter (· ≤ m)) = min t (m + 1) := by
  have : (range t).filter (· ≤ m) = range (min t (m + 1)) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

lemma harmonic_part (n t : ℕ) :
    ∑ j ∈ range t, (if j = 0 then (n:ℝ) else (n:ℝ) / j) * log 4
    ≤ n * log 4 * (2 + log (t:ℝ)) := by
  have l4 : 0 ≤ log (4:ℝ) := by positivity
  rcases Nat.eq_zero_or_pos t with ht | ht
  · rw [ht]; simp; positivity
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true]
  have hh : ∑ i ∈ range s, (n:ℝ) / ((i + 1 : ℕ) : ℝ) * log 4 = n * log 4 * (harmonic s : ℝ) := by
    rw [harmonic]; push_cast
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; field_simp
  have hb := harmonic_le_one_add_log s
  have hls : log (s:ℝ) ≤ log ((s + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  have hn0 : (0:ℝ) ≤ n * log 4 := by positivity
  have : (n:ℝ) * log 4 * (harmonic s : ℝ) ≤ n * log 4 * (1 + log ((s+1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0
  simp only [Nat.cast_add, Nat.cast_one] at hh this ⊢
  rw [hh]; nlinarith

theorem rad_sum_bound (n a K : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + K)
    (ha : 1 ≤ a) (hK : K + 1 ≤ n) (hprod : ∏ x ∈ S, x = n.factorial) :
    ∑ x ∈ S, log ((radical x : ℕ) : ℝ) ≤ n * log 4 * (2 + log (S.card : ℝ)) := by
  set t := S.card
  set P := Nat.primesBelow (n + 1)
  have l4 : 0 ≤ log (4:ℝ) := by positivity
  -- primes of elements are at most n
  have hsubP : ∀ x ∈ S, x.primeFactors ⊆ P := by
    intro x hx p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdx : p ∣ x := Nat.dvd_of_mem_primeFactors hp
    have hxn : x ∣ n.factorial := hprod ▸ Finset.dvd_prod_of_mem _ hx
    have := (Nat.Prime.dvd_factorial hpp).mp (hdx.trans hxn)
    simp only [P, Nat.mem_primesBelow]; exact ⟨by omega, hpp⟩
  -- rewrite as a sum over primes of counts
  have step1 : ∑ x ∈ S, log ((radical x : ℕ) : ℝ)
      = ∑ p ∈ P, log (p:ℝ) * (#(S.filter (p ∣ ·)) : ℝ) := by
    simp_rw [log_radical_eq]
    have : ∀ x ∈ S, ∑ p ∈ x.primeFactors, log (p:ℝ) = ∑ p ∈ P, if p ∣ x then log (p:ℝ) else 0 := by
      intro x hx
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro p hp; simp only [mem_filter]
        exact ⟨hsubP x hx hp, Nat.dvd_of_mem_primeFactors hp⟩
      · intro p hp hnot
        simp only [mem_filter] at hp
        exfalso; apply hnot
        have hpp : p.Prime := (Nat.mem_primesBelow.mp hp.1).2
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0] at hx
          have : (0:ℕ) ∣ n.factorial := hprod ▸ Finset.dvd_prod_of_mem _ hx
          exact Nat.factorial_ne_zero n (Nat.eq_zero_of_zero_dvd this)
        exact Nat.mem_primeFactors.mpr ⟨hpp, hp.2, hx0⟩
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- count bound
  have step2 : ∀ p ∈ P, (#(S.filter (p ∣ ·)) : ℝ) ≤ (#((range t).filter (· ≤ n / p)) : ℝ) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    rw [filter_range_le]
    have c1 : #(S.filter (p ∣ ·)) ≤ t := card_filter_le _ _
    have c2 := count_mult p a K hpp.pos S hS ha
    have c3 : (K + 1) / p ≤ n / p := Nat.div_le_div_right hK
    exact_mod_cast le_min c1 (by omega)
  have step3 : ∑ p ∈ P, log (p:ℝ) * (#((range t).filter (· ≤ n / p)) : ℝ)
      = ∑ j ∈ range t, ∑ p ∈ P.filter (fun p => j ≤ n / p), log (p:ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> simp
  -- each inner sum is a theta value
  have step4 : ∀ j ∈ range t, ∑ p ∈ P.filter (fun p => j ≤ n / p), log (p:ℝ)
      ≤ (if j = 0 then (n:ℝ) else (n:ℝ) / j) * log 4 := by
    intro j _
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      calc ∑ p ∈ P.filter (fun p => 0 ≤ n / p), log (p:ℝ) ≤ ∑ p ∈ P, log (p:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun p _ _ => log_natCast_nonneg p)
        _ ≤ n * log 4 := theta_le n
    · rw [if_neg hj]
      have hsub : P.filter (fun p => j ≤ n / p) ⊆ Nat.primesBelow (n / j + 1) := by
        intro p hp
        simp only [P, mem_filter, Nat.mem_primesBelow] at hp ⊢
        refine ⟨?_, hp.1.2⟩
        have hpp := hp.1.2
        have h1 : j * p ≤ n := (Nat.le_div_iff_mul_le hpp.pos).mp hp.2
        have h2 : p ≤ n / j := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hj)).mpr (by linarith)
        omega
      calc ∑ p ∈ P.filter (fun p => j ≤ n / p), log (p:ℝ)
          ≤ ∑ p ∈ Nat.primesBelow (n / j + 1), log (p:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)
        _ ≤ ((n / j : ℕ) : ℝ) * log 4 := theta_le (n / j)
        _ ≤ (n:ℝ) / j * log 4 := by
            apply mul_le_mul_of_nonneg_right _ l4
            exact Nat.cast_div_le
  have step5 := harmonic_part n t
  calc ∑ x ∈ S, log ((radical x : ℕ) : ℝ)
      = ∑ p ∈ P, log (p:ℝ) * (#(S.filter (p ∣ ·)) : ℝ) := step1
    _ ≤ ∑ p ∈ P, log (p:ℝ) * (#((range t).filter (· ≤ n / p)) : ℝ) := by
        apply Finset.sum_le_sum; intro p hp
        exact mul_le_mul_of_nonneg_left (step2 p hp) (log_natCast_nonneg p)
    _ = ∑ j ∈ range t, ∑ p ∈ P.filter (fun p => j ≤ n / p), log (p:ℝ) := step3
    _ ≤ ∑ j ∈ range t, (if j = 0 then (n:ℝ) else (n:ℝ) / j) * log 4 := Finset.sum_le_sum step4
    _ ≤ n * log 4 * (2 + log (t:ℝ)) := step5

end RadSum

