module
public import HeightBridge
public import PrimeSumMono
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-orientation bound for a consecutive pair cut out of a factorial

For a coprime pair `u + 1 = v` we add Tariolle's public `height_of_global` for `(u, v)` and for
`(v, u)`. At each prime the two local gains are compared with a charge against `primorial n`
and against `C(n, ⌊n/2⌋)·(n+1)`. The comparison needs only two facts about the primes of `u v`,
collected in `Costs`: they are at most `n`, and a prime dividing `u v` once divides `n!` at
most once. We then check `Costs` for the pairs of Theorems B and C,
`(x, x+1)` and `(x(x+2), (x+1)^2)`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard.Pairs
open Shape Real

/-- If `p k ≤ n` then `p^k ∣ n!`, in valuation form. -/
lemma le_val_factorial {n p k : ℕ} (hp : p.Prime) (hk : p * k ≤ n) :
    k ≤ n.factorial.factorization p := by
  have hdiv : (p * k).factorial ∣ n.factorial := Nat.factorial_dvd_factorial hk
  have hsub : (p * k).factorial.factorization p ≤ n.factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hdiv p
  have hval := Nat.factorization_factorial_mul (n := k) hp
  omega

/-- The two facts about the primes of `u v` that the estimate needs. -/
@[expose] public def Costs (n u v : ℕ) : Prop :=
  ∀ q : Nat.Primes,
    (0 < u.factorization q.val + v.factorization q.val → q.val ≤ n) ∧
    (u.factorization q.val + v.factorization q.val = 1 → n.factorial.factorization q.val ≤ 1)

/-- A prime of `u v` divides `primorial n`; a simple prime of `u v` divides `C(n, ⌊n/2⌋)(n+1)`. -/
lemma charge_ok {n u v : ℕ} (hcost : Costs n u v) (q : Nat.Primes) :
    (0 < u.factorization q.val + v.factorization q.val →
        1 ≤ (primorial n).factorization q.val) ∧
    (u.factorization q.val + v.factorization q.val = 1 →
        1 ≤ (n.choose (n / 2) * (n + 1)).factorization q.val) := by
  have hq := q.property
  obtain ⟨hsmall, hsimple⟩ := hcost q
  refine ⟨fun hpos => hq.factorization_pos_of_dvd (primorial_ne_zero n)
      (hq.dvd_primorial_iff.mpr (hsmall hpos)), fun hone => ?_⟩
  have hqn : q.val ≤ n := hsmall (by omega)
  have hhalf : n / 2 < q.val := by
    by_contra hle
    have h2 : 2 ≤ n.factorial.factorization q.val := le_val_factorial hq (by omega)
    have h1 := hsimple hone
    omega
  have hbin : n.choose (n / 2) ≠ 0 := (Nat.choose_pos (Nat.div_le_self n 2)).ne'
  apply hq.factorization_pos_of_dvd (mul_ne_zero hbin (Nat.succ_ne_zero n))
  rcases lt_or_ge (n - n / 2) q.val with hlt | hge
  · exact dvd_mul_of_dvd_left (hq.dvd_choose hhalf hlt hqn) _
  · exact dvd_mul_of_dvd_right ⟨2, by omega⟩ _

/-- Both orientations of the local gain at one prime, against the two charges. -/
lemma two_sided_gain (q : Nat.Primes) (k a b : ℕ) (ha : 0 < k → 1 ≤ a) (hb : k = 1 → 1 ≤ b) :
    0.464 * (k : ℝ) - 0.928 * a - 0.536 * b - 1.392 * (if q.val = 3 then 1 else 0) ≤
      gain q true k + gain q false k := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rcases Nat.lt_trichotomy k 1 with hk | rfl | hk
  · obtain rfl : k = 0 := by omega
    simp only [gain, ite_true, Nat.cast_zero, mul_zero, zero_sub]
    split_ifs <;> linarith
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha one_pos
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb rfl
    simp only [gain, one_ne_zero, ite_false, ite_true, Nat.cast_one]
    split_ifs <;> linarith
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha (by omega)
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp only [gain, rate, hk0, hk1, ite_false, ite_true, Bool.false_eq_true]
    split_ifs <;> linarith

/-- The per-prime comparison for a coprime pair. -/
lemma pair_charge {n u v : ℕ} (hpair : PrimitiveSum u v 1) (hcost : Costs n u v) (q : Nat.Primes) :
    0.464 * ((u.factorization q.val : ℝ) + v.factorization q.val) -
      0.928 * (primorial n).factorization q.val -
      0.536 * (n.choose (n / 2) * (n + 1)).factorization q.val -
      1.392 * (if q.val = 3 then 1 else 0) ≤
      contribution u v q + contribution v u q := by
  obtain ⟨hcA, hcB⟩ := charge_ok hcost q
  have key := two_sided_gain q _ _ _ hcA hcB
  have hzero : ∀ s, gain q s 0 = 0 := fun s => by simp [gain]
  by_cases hu : q.val ∣ u
  · have hv : v.factorization q.val = 0 := Nat.factorization_eq_zero_of_not_dvd fun hv =>
      q.property.not_dvd_one (hpair.ab.gcd_eq_one ▸ Nat.dvd_gcd hu hv)
    simp only [contribution, hv, hzero, add_zero, Nat.cast_zero] at key ⊢
    linarith
  · have hu0 : u.factorization q.val = 0 := Nat.factorization_eq_zero_of_not_dvd hu
    simp only [contribution, hu0, hzero, zero_add, Nat.cast_zero] at key ⊢
    linarith

/-- **Two-orientation bound** for a coprime pair `u + 1 = v` cut out of `n!`. -/
public theorem pair_bound_gen (hg : Global Shape.Local) {n u v : ℕ}
    (hpair : PrimitiveSum u v 1) (hcost : Costs n u v)
    (two : 1 ≤ u.factorization 2 + v.factorization 2)
    (three : 5 ≤ u.factorization 3 + v.factorization 3) :
    0.464 * (log u + log v) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 ≤
      2 * max (logHt u v 1 / 3) 10 + 4.666 := by
  -- left side as a prime sum
  have sU := HasPrimeSum.factorization u
  have sV := HasPrimeSum.factorization v
  have sP := HasPrimeSum.factorization (primorial n)
  have sB := HasPrimeSum.factorization (n.choose (n / 2) * (n + 1))
  have sLeft := ((((sU.add sV).const_mul 0.464).sub (sP.const_mul 0.928)).sub
    (sB.const_mul 0.536)).sub (HasPrimeSum.three.const_mul 1.392)
  -- right side: the two orientations
  have cUV : HasPrimeSum (contribution u v) (primeSum (contribution u v)) :=
    ⟨finite_contribution u v, rfl⟩
  have cVU : HasPrimeSum (contribution v u) (primeSum (contribution v u)) :=
    ⟨finite_contribution v u, rfl⟩
  have hcmp := primeSum_le sLeft (cUV.add cVU) (pair_charge hpair hcost)
  have hUV := height_of_global hg hpair two three
  have hVU := height_of_global hg hpair.bac (by omega) (by omega)
  have hsym : logHt v u 1 = logHt u v 1 := by unfold logHt; rw [max_left_comm]
  rw [hsym] at hVU
  linarith

variable {n : ℕ}

/-! ## Theorem B: `n! = x (x+1)` -/

lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) (hd : p ∣ n.factorial) : p ≤ n :=
  (Nat.Prime.dvd_factorial hp).mp hd

public theorem costsB {x : ℕ} (hx : 0 < x) (hf : n.factorial = x * (x+1)) :
    Costs n x (x+1) := by
  intro p
  have hfac : x.factorization p.val + (x+1).factorization p.val =
      n.factorial.factorization p.val := by
    rw [hf, Nat.factorization_mul hx.ne' (by omega)]; rfl
  refine ⟨fun hk => ?_, fun hk => by omega⟩
  rw [hfac] at hk
  exact prime_le_of_dvd_factorial p.property (Nat.dvd_of_factorization_pos hk.ne')

public theorem primitiveB {x : ℕ} (hx : 0 < x) : PrimitiveSum x (x+1) 1 :=
  ⟨hx, by omega, by omega, by simp [Nat.coprime_self_add_right], by simp, by simp,
    Or.inr (Or.inl rfl)⟩

public theorem smallB {x : ℕ} (hn : 15 ≤ n) (hx : 0 < x) (hf : n.factorial = x * (x+1)) :
    1 ≤ x.factorization 2 + (x+1).factorization 2 ∧
    5 ≤ x.factorization 3 + (x+1).factorization 3 := by
  have e : ∀ q, x.factorization q + (x+1).factorization q = n.factorial.factorization q := by
    intro q; rw [hf, Nat.factorization_mul hx.ne' (by omega)]; rfl
  rw [e, e]
  exact ⟨le_val_factorial Nat.prime_two (by omega), le_val_factorial Nat.prime_three (by omega)⟩

public theorem boundB (hg : Global Shape.Local) {x : ℕ} (hn : 15 ≤ n) (hx : 0 < x)
    (hf : n.factorial = x * (x+1)) :
    0.464 * (log x + log ((x+1:ℕ):ℝ)) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 ≤
      2 * max (log ((x+1:ℕ):ℝ) / 3) 10 + 4.666 := by
  obtain ⟨two, three⟩ := smallB hn hx hf
  have hmain := pair_bound_gen hg (primitiveB hx) (costsB hx hf) two three
  have hht : logHt x (x+1) 1 = log ((x+1:ℕ):ℝ) := by
    unfold logHt; rw [max_eq_left (by omega : 1 ≤ x + 1), max_eq_right (by omega : x ≤ x + 1)]
  rwa [hht] at hmain

/-! ## Theorem C: `n! = x (x+1) (x+2)` -/

lemma sqC (x : ℕ) : (x+1)^2 = x*(x+2) + 1 := by ring

public theorem primitiveC {x : ℕ} (hx : 0 < x) : PrimitiveSum (x*(x+2)) ((x+1)^2) 1 := by
  refine ⟨by positivity, by positivity, by omega, ?_, by simp, by simp, Or.inr (Or.inl (sqC x))⟩
  rw [sqC]; simp [Nat.coprime_self_add_right]

public theorem costsC {x : ℕ} (hx : 0 < x) (hf : n.factorial = x * (x+1) * (x+2)) :
    Costs n (x*(x+2)) ((x+1)^2) := by
  intro p
  have hx2 : x + 2 ≠ 0 := by omega
  have hx1 : x + 1 ≠ 0 := by omega
  have hnf : n.factorial.factorization p.val =
      x.factorization p.val + (x+1).factorization p.val + (x+2).factorization p.val := by
    rw [hf, Nat.factorization_mul (mul_ne_zero hx.ne' hx1) hx2,
      Nat.factorization_mul hx.ne' hx1]; rfl
  have hk : (x*(x+2)).factorization p.val + ((x+1)^2).factorization p.val =
      n.factorial.factorization p.val + (x+1).factorization p.val := by
    rw [Nat.factorization_mul hx.ne' hx2, Nat.factorization_pow, hnf]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [hk] at h0
    have hd : p.val ∣ n.factorial := by
      rcases Nat.eq_zero_or_pos ((x+1).factorization p.val) with h | h
      · rw [h] at h0; exact Nat.dvd_of_factorization_pos (by omega)
      · exact (Nat.dvd_of_factorization_pos h.ne').trans ⟨x * (x+2), by rw [hf]; ring⟩
    exact prime_le_of_dvd_factorial p.property hd
  · rw [hk] at h1; omega

public theorem smallC {x : ℕ} (hn : 15 ≤ n) (hx : 0 < x) (hf : n.factorial = x * (x+1) * (x+2)) :
    1 ≤ (x*(x+2)).factorization 2 + ((x+1)^2).factorization 2 ∧
    5 ≤ (x*(x+2)).factorization 3 + ((x+1)^2).factorization 3 := by
  have hx2 : x + 2 ≠ 0 := by omega
  have hx1 : x + 1 ≠ 0 := by omega
  have e : ∀ q, n.factorial.factorization q ≤
      (x*(x+2)).factorization q + ((x+1)^2).factorization q := by
    intro q
    rw [hf, Nat.factorization_mul (mul_ne_zero hx.ne' hx1) hx2,
      Nat.factorization_mul hx.ne' hx1, Nat.factorization_mul hx.ne' hx2, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; omega
  exact ⟨(le_val_factorial Nat.prime_two (by omega)).trans (e 2),
    (le_val_factorial Nat.prime_three (by omega)).trans (e 3)⟩

public theorem boundC (hg : Global Shape.Local) {x : ℕ} (hn : 15 ≤ n) (hx : 0 < x)
    (hf : n.factorial = x * (x+1) * (x+2)) :
    0.464 * (log ((x*(x+2):ℕ):ℝ) + log (((x+1)^2:ℕ):ℝ)) - 0.928 * log (primorial n) -
        0.536 * log ((n.choose (n / 2) * (n + 1) : ℕ) : ℝ) - 1.392 * log 3 ≤
      2 * max (log (((x+1)^2:ℕ):ℝ) / 3) 10 + 4.666 := by
  obtain ⟨two, three⟩ := smallC hn hx hf
  have hmain := pair_bound_gen hg (primitiveC hx) (costsC hx hf) two three
  have hle : x * (x + 2) ≤ (x + 1) ^ 2 := by rw [sqC]; omega
  have hht : logHt (x*(x+2)) ((x+1)^2) 1 = log (((x+1)^2:ℕ):ℝ) := by
    unfold logHt
    rw [max_eq_left (Nat.one_le_pow _ _ (Nat.succ_pos x)), max_eq_right hle]
  rwa [hht] at hmain

#print axioms pair_bound_gen
#print axioms boundB
#print axioms boundC
end OAI.NumberTheory.Beal.Cyclic.Brocard.Pairs
