module

public import BrocardErdos.Height3
public import BrocardErdos.PrimeSumMono
public import BrocardErdos.EndpointBC
public import BrocardErdos.Erdos393
public import BrocardErdos.PairHeight

@[expose] public section

/-!
# Erdős Problem #393: `f(n) → ∞`

For every `K`, once `n` is large, `n!` is not a product of two or more distinct integers lying
in a window `[a, a + K]`. In the notation of `Erdos393.lean`: `¬ SpreadProduct n! K`, so
`f(n) > K`.

Proof: take the two ends `u < v` of the window. Both divide `n!`, so all their primes are at most
`n`, and `v - u ≤ K`. After removing `gcd(u, v)` they form a coprime triple `u' + d' = v'`.
The three-term height bound (`Height3.lean`), applied in both orientations, gives
`log v ≤ 19.2 n + O_K(1)`. But `n! ≤ v^(K+1)`, so `n log n - n ≤ (K+1)(19.2 n + O_K(1))`,
which fails for large `n`.
-/

open Real OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard.Three
open BrocardErdos.PairHeight OAI.NumberTheory.Beal.Cyclic.Brocard OAI.NumberTheory.Beal

namespace FnInfinity

noncomputable section

/-- The pointwise lower bound for the two orientations. -/
def lowF (n u v : ℕ) (p : Nat.Primes) : ℝ :=
  0.464 * ((u*v).factorization p.val : ℝ)
    - (0.464 * ((u*v).factorization 2 : ℝ) + 6) * (if p.val = 2 then 1 else 0)
    - (0.464 * ((u*v).factorization 3 : ℝ) + 6) * (if p.val = 3 then 1 else 0)
    - 3 * ((primorial n).factorization p.val : ℝ)

lemma hasLowF (n u v : ℕ) : HasPrimeSum (lowF n u v)
    (0.464 * log ((u*v : ℕ) : ℝ) - (0.464 * ((u*v).factorization 2 : ℝ) + 6) * log 2
      - (0.464 * ((u*v).factorization 3 : ℝ) + 6) * log 3 - 3 * log (primorial n)) := by
  have h := ((((HasPrimeSum.factorization (u*v)).const_mul 0.464).sub
    (HasPrimeSum.two.const_mul (0.464 * ((u*v).factorization 2 : ℝ) + 6))).sub
    (HasPrimeSum.three.const_mul (0.464 * ((u*v).factorization 3 : ℝ) + 6))).sub
    ((HasPrimeSum.factorization (primorial n)).const_mul 3)
  exact h.congr (fun p => by simp [lowF])

lemma costC_ge (k : ℕ) : -(2/3 : ℝ) ≤ costC k := by
  unfold costC
  split_ifs with h
  · norm_num
  · have : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact le_min (by norm_num) (by linarith)

lemma gain_pair (p : Nat.Primes) (hp3 : p.val ≠ 3) (k : ℕ) (hk : 0 < k) :
    0.464 * (k:ℝ) - 3 ≤ pgain p true k + pgain p false k := by
  unfold pgain pairSlope
  rw [if_neg hk.ne', if_neg hk.ne']
  by_cases h1 : k = 1
  · subst h1; norm_num
  · simp only [if_neg h1, if_neg hp3, if_true, Bool.false_eq_true, if_false, sub_zero]
    have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    linarith

lemma pointwise {n u v d : ℕ} (h : PrimitiveSum u v d)
    (hsmooth : ∀ p, p.Prime → p ∣ u*v*d → p ≤ n) (p : Nat.Primes) :
    lowF n u v p ≤ contribution3 u v d p + contribution3 v u d p := by
  have hu := h.a_pos.ne'
  have hv := h.b_pos.ne'
  have hpr : (0:ℝ) ≤ ((primorial n).factorization p.val : ℝ) := by positivity
  have hfac : (u*v).factorization p.val = u.factorization p.val + v.factorization p.val := by
    rw [Nat.factorization_mul hu hv]; rfl
  by_cases p23 : p.val = 2 ∨ p.val = 3
  · simp only [contribution3, if_pos p23]
    rcases p23 with p2 | p3
    · have : p.val ≠ 3 := by omega
      simp only [lowF, p2, if_true, if_neg (show (2:ℕ) ≠ 3 by norm_num)]
      have e : (u*v).factorization p.val = (u*v).factorization 2 := by rw [p2]
      rw [p2] at hpr
      nlinarith
    · simp only [lowF, p3, if_true, if_neg (show (3:ℕ) ≠ 2 by norm_num)]
      rw [p3] at hpr
      nlinarith
  push_neg at p23
  have hp := p.property
  have prim1 : p.val ∣ u*v*d → (1:ℝ) ≤ ((primorial n).factorization p.val : ℝ) := by
    intro hd
    have := hp.factorization_pos_of_dvd (primorial_ne_zero n)
      (hp.dvd_primorial_iff.mpr (hsmooth _ hp hd))
    exact_mod_cast this
  simp only [contribution3, if_neg (show ¬ (p.val = 2 ∨ p.val = 3) by push_neg; exact p23),
    lowF, if_neg p23.1, if_neg p23.2, mul_zero, sub_zero, hfac]
  set ku := u.factorization p.val
  set kv := v.factorization p.val
  set kd := d.factorization p.val
  have zero_or : ku = 0 ∨ kv = 0 := by
    by_contra hc; push_neg at hc
    have a := Nat.dvd_of_factorization_pos hc.1
    have b := Nat.dvd_of_factorization_pos hc.2
    exact hp.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd a b)
  have g0 : ∀ s : Bool, pgain p s 0 = 0 := fun s => rfl
  by_cases hkd : kd = 0
  · rw [hkd]
    simp only [costC, if_true, add_zero]
    by_cases hk : ku + kv = 0
    · have e1 : ku = 0 := by omega
      have e2 : kv = 0 := by omega
      rw [e1, e2, g0, g0]; push_cast; nlinarith
    · have hdvd : p.val ∣ u*v*d := by
        rcases zero_or with e | e
        · have : 0 < kv := by omega
          exact (Nat.dvd_of_factorization_pos this.ne').trans ⟨u*d, by ring⟩
        · have : 0 < ku := by omega
          exact (Nat.dvd_of_factorization_pos this.ne').trans ⟨v*d, by ring⟩
      have p1 := prim1 hdvd
      rcases zero_or with e | e
      · rw [e, g0, g0, zero_add]
        have := gain_pair p p23.2 kv (by omega)
        push_cast; rw [zero_add]; linarith
      · rw [e, g0, g0, add_zero]
        have := gain_pair p p23.2 ku (by omega)
        push_cast; rw [add_zero]; linarith
  · have hdvd : p.val ∣ u*v*d :=
      (Nat.dvd_of_factorization_pos hkd).trans ⟨u*v, by ring⟩
    have p1 := prim1 hdvd
    have pd : p.val ∣ d := Nat.dvd_of_factorization_pos hkd
    have zu : ku = 0 := by
      by_contra hc
      exact hp.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_factorization_pos hc) pd)
    have zv : kv = 0 := by
      by_contra hc
      exact hp.not_dvd_one (h.bc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_factorization_pos hc) pd)
    rw [zu, zv, g0, g0]
    have := costC_ge kd
    push_cast; linarith

/-- The height bound for the two ends of a window. -/
theorem pair_log (hg : Global Shape.Local) {n u v d : ℕ} (h : PrimitiveSum u v d)
    (hvd : v = u + d)
    (hsmooth : ∀ p, p.Prime → p ∣ u*v*d → p ≤ n) (hdiv : u*v ∣ n.factorial) :
    (0.928 - 2/3) * log v ≤ 0.464 * log ((d:ℝ) + 1) + 6 * n + 41 := by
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
  have hc := primeSum_le (hasLowF n u v) (hf1.add hf2) (pointwise h hsmooth)
  -- elementary bounds
  have hnf := Nat.factorial_ne_zero n
  have huv0 : u*v ≠ 0 := mul_ne_zero h.a_pos.ne' h.b_pos.ne'
  have hv2 : ((u*v).factorization 2 : ℝ) ≤ n := by
    have a := (Nat.factorization_le_iff_dvd huv0 hnf).mpr hdiv 2
    have b := Nat.factorization_factorial_le_div_pred Nat.prime_two n
    have : (u*v).factorization 2 ≤ n := by simp at b; omega
    exact_mod_cast this
  have hv3 : ((u*v).factorization 3 : ℝ) ≤ n := by
    have a := (Nat.factorization_le_iff_dvd huv0 hnf).mpr hdiv 3
    have b := Nat.factorization_factorial_le_div_pred Nat.prime_three n
    have : (u*v).factorization 3 ≤ n := by
      have : n / (3 - 1) ≤ n := Nat.div_le_self _ _
      omega
    exact_mod_cast this
  have hprim : log (primorial n : ℝ) ≤ 1.388 * n := by
    have h4 := EndpointBC.log_primorial_le n
    have : log (4 : ℝ) ≤ 1.388 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast h.a_pos
  have hd1 : (0:ℝ) < (d:ℝ) + 1 := by positivity
  have hvu : (v:ℝ) ≤ u * ((d:ℝ) + 1) := by
    have : (v:ℝ) = u + d := by exact_mod_cast hvd
    rw [this]; nlinarith
  have hlogu : log v - log ((d:ℝ)+1) ≤ log u := by
    have := Real.log_le_log (by exact_mod_cast h.b_pos) hvu
    rw [Real.log_mul (by positivity) hd1.ne'] at this
    linarith
  have hlog2 : log 2 ≤ (0.7:ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hlog3 : log 3 ≤ (2:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  have hl2 : 0 ≤ log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hmax : ∀ L : ℝ, 0 ≤ L → max (L/3) 10 ≤ L/3 + 10 :=
    fun L hL => max_le (by linarith) (by linarith)
  have hv0 : 0 ≤ log (v:ℝ) := Real.log_nonneg (by exact_mod_cast h.b_pos)
  have m1 := hmax _ hv0
  rw [show ((u*v : ℕ) : ℝ) = (u:ℝ) * v by push_cast; ring,
    Real.log_mul (by have := h.a_pos; positivity) (by have := h.b_pos; positivity)] at hc
  have hn0 : (0:ℝ) ≤ n := by positivity
  have t2 : (0.464 * ((u*v).factorization 2 : ℝ) + 6) * log 2 ≤ (0.464 * n + 6) * 0.7 := by
    apply mul_le_mul (by linarith) hlog2 hl2 (by positivity)
  have t3 : (0.464 * ((u*v).factorization 3 : ℝ) + 6) * log 3 ≤ (0.464 * n + 6) * 2 := by
    apply mul_le_mul (by linarith) hlog3 hl3 (by positivity)
  nlinarith


/-- **Erdős Problem #393: `f(n) → ∞`.** For every width `K`, from some point on `n!` is not a
    product of two or more distinct integers in any window `[a, a + K]`. -/
theorem not_spread (hg : Global Shape.Local) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ SpreadProduct n.factorial K := by
  set Lk : ℝ := log ((K:ℝ) + 1) with hLk
  have hLk0 : 0 ≤ Lk := Real.log_nonneg (by have h : (0:ℝ) ≤ K := (by positivity); linarith)
  set Q : ℝ := ((K:ℝ) + 1) * (180 + 3 * Lk) with hQ
  refine ⟨⌈Real.exp (Q + 1)⌉₊ + K + 1, fun n hn => ?_⟩
  rintro ⟨s, hc, hp, a, hs⟩
  have hnK : K < n := by omega
  have hnE : Real.exp (Q + 1) < n := by
    have := Nat.le_ceil (Real.exp (Q + 1))
    have : (⌈Real.exp (Q + 1)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (show ⌈Real.exp (Q+1)⌉₊ + 1 ≤ n by omega)
    linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : Q + 1 < log n := by
    have := Real.log_lt_log (Real.exp_pos _) hnE
    rwa [Real.log_exp] at this
  -- the two ends of the window
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  set u := s.min' hne with hu_def
  set v := s.max' hne with hv_def
  have hus : u ∈ s := Finset.min'_mem s hne
  have hvs : v ∈ s := Finset.max'_mem s hne
  have huv : u < v := Finset.min'_lt_max'_of_card s (by omega)
  have hua : a ≤ u := (Finset.mem_Icc.mp (hs hus)).1
  have hva : v ≤ a + K := (Finset.mem_Icc.mp (hs hvs)).2
  have h0 : 0 ∉ s := by
    intro h0
    have := Finset.prod_eq_zero h0 (f := fun x => x) rfl
    rw [this] at hp; exact Nat.factorial_ne_zero n hp.symm
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun e => h0 (e ▸ hus))
  have hdiv : u * v ∣ n.factorial := by
    rw [← hp]
    have hsub : ({u, v} : Finset ℕ) ⊆ s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hsub
    rwa [Finset.prod_pair huv.ne] at this
  -- remove the gcd
  set g := Nat.gcd u v with hg_def
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hu0
  set u0 := u / g
  set v0 := v / g
  have hu' : u = g * u0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
  have hv' : v = g * v0 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
  have hcop : Nat.Coprime u0 v0 := Nat.coprime_div_gcd_div_gcd hg0
  have hlt : u0 < v0 := by
    by_contra hh; push_neg at hh
    have : g * v0 ≤ g * u0 := Nat.mul_le_mul_left g hh
    omega
  set d0 := v0 - u0
  have hvd : v0 = u0 + d0 := by omega
  have hgd : g * d0 ≤ K := by
    have : g * d0 = v - u := by rw [hu', hv', Nat.mul_sub]
    omega
  have hd0K : d0 ≤ K := by nlinarith
  have hu00 : 0 < u0 := by
    rcases Nat.eq_zero_or_pos u0 with e | e
    · rw [e, mul_zero] at hu'; omega
    · exact e
  have cop' : Nat.Coprime u0 d0 := Nat.coprime_self_add_right.mp (hvd ▸ hcop)
  have hprim : PrimitiveSum u0 v0 d0 :=
    ⟨hu00, by omega, by omega, hcop, by rw [hvd]; exact Nat.coprime_add_self_left.mpr cop',
      cop', Or.inr (Or.inl hvd)⟩
  have hdivu : u ∣ n.factorial := (Dvd.intro v rfl).trans hdiv
  have hdivv : v ∣ n.factorial := (Dvd.intro_left u rfl).trans hdiv
  have hsmooth : ∀ p, p.Prime → p ∣ u0*v0*d0 → p ≤ n := by
    intro p pp hd
    rcases (Nat.Prime.dvd_mul pp).mp hd with hd | hd
    · rcases (Nat.Prime.dvd_mul pp).mp hd with hd | hd
      · exact (Nat.Prime.dvd_factorial pp).mp
          ((hd.trans (Dvd.intro_left g hu'.symm)).trans hdivu)
      · exact (Nat.Prime.dvd_factorial pp).mp
          ((hd.trans (Dvd.intro_left g hv'.symm)).trans hdivv)
    · have := Nat.le_of_dvd (by omega) hd; omega
  have hdiv0 : u0 * v0 ∣ n.factorial :=
    (mul_dvd_mul (Dvd.intro_left g hu'.symm) (Dvd.intro_left g hv'.symm)).trans hdiv
  have hpl := pair_log hg hprim hvd hsmooth hdiv0
  -- logs
  have hd0L : log ((d0:ℝ) + 1) ≤ Lk :=
    Real.log_le_log (by positivity) (by have h : (d0:ℝ) ≤ K := (by exact_mod_cast hd0K); linarith)
  have hgK : (g:ℝ) ≤ K + 1 := by
    have : g ≤ K := by
      have : g ≤ g * d0 := Nat.le_mul_of_pos_right g (by omega)
      omega
    have : (g:ℝ) ≤ K := by exact_mod_cast this
    linarith
  have hlogg : log (g:ℝ) ≤ Lk := Real.log_le_log (by exact_mod_cast hg0) hgK
  have hv00 : (0:ℝ) < v0 := by exact_mod_cast (show 0 < v0 by omega)
  have hlogv : log (v:ℝ) = log (g:ℝ) + log (v0:ℝ) := by
    rw [hv', Nat.cast_mul, Real.log_mul (by exact_mod_cast hg0.ne') hv00.ne']
  -- n! ≤ v^(K+1)
  have hcard : s.card ≤ K + 1 := by
    have := Finset.card_le_card hs; rwa [Nat.card_Icc, show a + K + 1 - a = K + 1 by omega] at this
  have hpow : n.factorial ≤ v ^ (K+1) := by
    rw [← hp]
    calc (∏ x ∈ s, x) ≤ v ^ s.card :=
          Finset.prod_le_pow_card s (fun x => x) v (fun x hx => Finset.le_max' s x hx)
      _ ≤ v ^ (K+1) := Nat.pow_le_pow_right (by omega) hcard
  have hlogfac : log (n.factorial : ℝ) ≤ ((K:ℝ) + 1) * log (v:ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ (v:ℝ) ^ (K+1) := by exact_mod_cast hpow
    have := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hfl : (n:ℝ) * (log (n:ℝ) - 1) ≤ log (n.factorial:ℝ) := by
    have := EndpointBC.log_factorial_lower n; linarith
  have hlv0 : 0 ≤ log (v0:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ v0 by omega))
  -- assemble: n (log n - 1) ≤ Q n < n (log n - 1)
  have hv0b : log (v0:ℝ) ≤ 2 * Lk + 23 * n + 157 := by
    have : (0.928 - 2/3 : ℝ) = 0.784/3 := by norm_num
    rw [this] at hpl
    nlinarith
  have hK0 : (0:ℝ) ≤ K := by positivity
  have hup : ((K:ℝ) + 1) * log (v:ℝ) ≤ Q * n := by
    rw [hlogv, hQ]
    have e1 : log (g:ℝ) + log (v0:ℝ) ≤ 3 * Lk + 23 * n + 157 := by linarith
    have e2 : 3 * Lk + 23 * n + 157 ≤ (180 + 3 * Lk) * n := by nlinarith
    have := mul_le_mul_of_nonneg_left (e1.trans e2) (show (0:ℝ) ≤ (K:ℝ) + 1 by linarith)
    linarith
  have hlow : Q * n < n * (log n - 1) := by
    have := mul_lt_mul_of_pos_left (show Q < log n - 1 by linarith) (show (0:ℝ) < n by linarith)
    linarith
  linarith

/-- `f(n) → ∞` with the deep input discharged by OpenAI's Lean proof. -/
theorem erdos393_tendsto (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ¬ SpreadProduct n.factorial K :=
  not_spread beal_global K

end
end FnInfinity
