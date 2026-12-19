module

public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.PrimitiveSum
public import OAI.NumberTheory.Beal.Jets.Peel
public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.Bridge
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The height bound for a coprime pair `A + 1 = J`

We apply OpenAI's global inequality `Cyclic.Global` to the point `(√J + √A)/(√J − √A)` with the
hexagonal shape at `q = 4`. At a prime `p` the two square roots are `p`-adic units, and the point
is close to `1` when `p ∣ A` and close to `−1` when `p ∣ J`. The local gain at a prime of
multiplicity `k` is `pgain`: `0` for `k = 0`, `−1/2` for `k = 1`, and `pairSlope · (k − 2)` for
`k ≥ 2` (shifted by `3` at `p = 3`), with slope `0.309` near `1` and `0.155` near `−1`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BrocardErdos.PairHeight

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

/-! ## Square roots of integers -/

/-- A square root of `±A` has half the valuation of `A`, with the jet lost to the factor 2. -/
lemma sqrt_jet (hX : X.natAbs = A) (hA : 0 < A) (hx : x ^ 2 = X) :
    JExact x ((A.factorization p.val : ℝ) / 2) ((A.factorization p.val : ℝ) / 2 - 1 - w p) := by
  have hX' := int_exact p hX hA
  rw [← hx] at hX'
  have := hX'.of_pow (two p)
  simpa only [Nat.cast_ofNat] using this

/-- If `p ∤ A` and `p` is odd, a square root of `±A` is an exact unit. -/
public lemma sqrt_unit (hX : X.natAbs = A) (hA : 0 < A) (hx : x ^ 2 = X)
    (hp : A.factorization p.val = 0) (hp2 : p.val ≠ 2) : JExact x 0 0 := by
  have hX' := int_exact p hX hA
  rw [hp, Nat.cast_zero] at hX'
  have hsq : JExact (x ^ 2) 0 (0 - 0) := by
    rw [hx, sub_zero]; exact (JBound.intCast X).exact hX'.val
  have := hsq.of_pow (two p)
  simpa [w, hp2] using this

/-- `2x / z` for a root `x` of valuation `m/2` and a unit `z`. -/
lemma two_mul_div {m : ℝ} (hx : JExact x (m / 2) (m / 2 - 1 - w p))
    (hz : JExact y 0 (-1 - w p)) : JBound (2 * x / y) (m / 2) (m / 2 - 1) := by
  have h2 := (JBound.natCast (p := p.val) 2).exact (two p)
  rw [Nat.cast_ofNat] at h2
  have hw := w_bounds p
  refine ((h2.mul hx).div hz).bound.mono (by linarith) ?_
  simp only [neg_zero, zero_add]
  refine le_min ?_ (le_min ?_ ?_) <;> linarith

/-- A square root of `±A` is integral, losing at most the factor 2. -/
lemma sqrt_coarse (hX : X.natAbs = A) (hA : 0 < A) (hx : x ^ 2 = X) :
    JBound x 0 (-1 - w p) :=
  (sqrt_jet hX hA hx).bound.mono (by positivity)
    (by linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ A.factorization p.val)])

/-- The point `(y+x)/(y−x)` for `y² − x² = 1`: both factors are units, and the point is close
to `1` to order `v_p(A)/2` and close to `−1` to order `v_p(J)/2`. -/
theorem pair_jets (h : PrimitiveSum A J 1) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y - X = (1:ℕ)) (hx : x ^ 2 = X) (hy : y ^ 2 = Y) :
    VExact p.val (y + x) 0 ∧ VExact p.val (y - x) 0 ∧
    JBound ((y + x) / (y - x) - 1) ((A.factorization p.val : ℝ) / 2)
      ((A.factorization p.val : ℝ) / 2 - 1) ∧
    JBound ((y + x) / (y - x) - -1) ((J.factorization p.val : ℝ) / 2)
      ((J.factorization p.val : ℝ) / 2 - 1) := by
  have jx := sqrt_jet (p := p) hX h.a_pos hx
  have jy := sqrt_jet (p := p) hY h.b_pos hy
  have cx := sqrt_coarse (p := p) hX h.a_pos hx
  have cy := sqrt_coarse (p := p) hY h.b_pos hy
  have hprod : (y + x) * (y - x) = 1 := by
    rw [← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]; simp
  obtain ⟨hplus, hminus⟩ := unit_factors (p := p) (x := y + x) (y := y - x)
    (by rw [hprod]; exact JExact.one.val) (cy.add cx).val (cy.sub cx).val
  have dminus := (cy.sub cx).exact hminus
  have e1 : (y + x) / (y - x) - 1 = 2 * x / (y - x) := by field_simp [hminus.ne]; ring
  have e2 : (y + x) / (y - x) - -1 = 2 * y / (y - x) := by field_simp [hminus.ne]; ring
  exact ⟨hplus, hminus, e1 ▸ two_mul_div jx dminus, e2 ▸ two_mul_div jy dminus⟩

/-! ## Local gains -/

/-- The slope of the gain: `0.309` near `1` (short), `0.155` near `−1`. -/
@[expose] public def pairSlope (s : Bool) : ℝ := if s then 0.309 else 0.155

public lemma slope_le_score (s : Bool) : 2 * pairSlope s ≤ score 4 (hex.weightLog s) 1 1 := by
  cases s
  · simp only [pairSlope, score, weightLog, Bool.false_eq_true, ite_false]; beal_num
  · simp only [pairSlope, score, weightLog, ite_true]; beal_num

/-- The local gain at a prime of multiplicity `k`. -/
@[expose] public def pgain (p : Nat.Primes) (s : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then -1/2
  else pairSlope s * ((k:ℝ) - 2 - if p.val = 3 then 3 else 0)

@[simp] public lemma pgain_zero (s : Bool) : pgain p s 0 = 0 := rfl

/-- A point within `k/2` of `ε s` earns `pgain p s k` (at `p = 3` we need `k ≥ 5`). -/
public theorem pgain_local (s : Bool) {k : ℕ} (hk : 0 < k) (h3 : p.val = 3 → 5 ≤ k)
    (h : JBound (x - ε s) ((k:ℝ) / 2) ((k:ℝ) / 2 - 1)) :
    hex.Local p 4 x (pgain p s k) := by
  unfold pgain
  rw [if_neg hk.ne']
  rcases eq_or_ne p.val 3 with hp | hp
  · -- `p = 3`: depth `k/2 − 5/2`
    have k5 := h3 hp
    have k5' : (5:ℝ) ≤ k := by exact_mod_cast k5
    rw [if_neg (by omega), if_pos hp]
    refine Local.scaled s ((k:ℝ)/2 - 5/2) 1 (2 * pairSlope s) h ?_ (by linarith) zero_le_one le_rfl
      ?_ ?_ (slope_le_score s) ?_
    · norm_num [vd, wild, n, hp]; linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
    · cases s <;> norm_num [pairSlope, vd, vf, wild, n, hp] <;> linarith
  rw [if_neg hp]
  rcases eq_or_ne k 1 with rfl | hk1
  · -- a simple prime: the light clause
    rw [if_pos rfl]
    exact .light s h (by norm_num [vd, wild, n, hp]) (by cases s <;> norm_num [depth, vd, vf, wild, n, hp])
  rw [if_neg hk1]
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  refine Local.scaled s ((k:ℝ)/2 - 1) 1 (2 * pairSlope s) h ?_ (by linarith) zero_le_one le_rfl
    ?_ ?_ (slope_le_score s) ?_
  · norm_num [vd, wild, n, hp]; linarith
  · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
  · cases s <;> norm_num [depth, vd, vf, wild, n, hp]
  · cases s <;> norm_num [pairSlope, vd, vf, wild, n, hp] <;> linarith

/-- The total gain of the pair at `p`. -/
@[expose] public def pairGain (A J : ℕ) (q : Nat.Primes) : ℝ :=
  pgain q true (A.factorization q.val) + pgain q false (J.factorization q.val)

public lemma pairGain_finite (A J : ℕ) : (pairGain A J).HasFiniteSupport := by
  apply ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization J).fin).subset
  intro q hq
  by_contra hout
  simp only [Function.mem_support, Set.mem_union, not_or, not_not] at hout
  have e1 : A.factorization q.val = 0 := by exact_mod_cast hout.1
  have e2 : J.factorization q.val = 0 := by exact_mod_cast hout.2
  exact hq (by simp [pairGain, e1, e2])

/-- The local condition at one prime for the pair. -/
theorem pair_local (h : PrimitiveSum A J 1)
    (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y - X = (1:ℕ)) (hx : x ^ 2 = X) (hy : y ^ 2 = Y) :
    hex.Local p 4 ((y + x) / (y - x)) (pairGain A J p) ∧ hex.padMin (y + x) (y - x) = 0 := by
  obtain ⟨hplus, hminus, nearOne, nearNeg⟩ := pair_jets (p := p) h hX hY hd hx hy
  have hpad : hex.padMin (y + x) (y - x) = 0 := by
    rw [padMin, hplus.padVal, hminus.padVal, min_self, mul_zero]
  refine ⟨?_, hpad⟩
  have coprime : ¬(p.val ∣ A ∧ p.val ∣ J) := fun ⟨ha, hj⟩ =>
    p.property.not_dvd_one (by simpa [h.ab.gcd_eq_one] using Nat.dvd_gcd ha hj)
  have three : p.val = 3 → 5 ≤ A.factorization p.val + J.factorization p.val := by
    rintro hp; rw [hp]; exact h3
  unfold pairGain
  by_cases ha : p.val ∣ A
  · have hJ0 : J.factorization p.val = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hj => coprime ⟨ha, hj⟩
    rw [hJ0, pgain_zero, add_zero]
    exact pgain_local true (Nat.Prime.factorization_pos_of_dvd p.2 h.a_pos.ne' ha)
      (fun e => by simpa [hJ0] using three e) nearOne
  have hA0 : A.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd ha
  rw [hA0, pgain_zero, zero_add]
  by_cases hj : p.val ∣ J
  · exact pgain_local false (Nat.Prime.factorization_pos_of_dvd p.2 h.b_pos.ne' hj)
      (fun e => by simpa [hA0] using three e) nearNeg
  have hJ0 : J.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hj
  have hp3 : p.val ≠ 3 := fun e => by have := three e; omega
  have hp2 : p.val ≠ 2 := fun e => by rw [e] at hA0 hJ0; omega
  have ux := (sqrt_unit hX h.a_pos hx hA0 hp2).bound
  have uy := (sqrt_unit hY h.b_pos hy hJ0 hp2).bound
  have ratio : JExact ((y + x) / (y - x)) 0 (0 - 0) := by
    have := ((uy.add ux).exact hplus).div ((uy.sub ux).exact hminus)
    simpa using this
  rw [hJ0, pgain_zero]
  exact Local.inactive ratio le_rfl (by norm_num [vd, wild, n, hp3])

/-- Every integer has a square root in `Qbar`. -/
public lemma exists_sq (Z : ℤ) : ∃ z : Qbar, z ^ 2 = Z :=
  IsAlgClosed.exists_pow_nat_eq _ two_pos

/-- **Pair height bound.** For coprime `A + 1 = J` with `2 ∣ AJ` and `3^5 ∣ AJ`,
`∑_p pairGain(p) log p ≤ max(log J / 3, 10) + 2.333`. -/
public theorem pair_height (hg : Global Shape.Local)
    (h : PrimitiveSum A J 1) (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    primeSum (pairGain A J) ≤ max (logHt A J 1 / 3) 10 + 2.333 := by
  have a1 := h.a_pos
  have b1 := h.b_pos
  have c1 := h.c_pos
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := exists_sq X
  obtain ⟨y, hy⟩ := exists_sq Y
  have sx : ∀ {K : Type} [CommRing K] (σ : Qbar →+* K), σ x ^ 2 = X := fun σ => by
    rw [← map_pow, hx, map_intCast]
  have sy : ∀ {K : Type} [CommRing K] (σ : Qbar →+* K), σ y ^ 2 = Y := fun σ => by
    rw [← map_pow, hy, map_intCast]
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, hcard, hmem, hstable, havoid⟩ := envelope ω hx hy (by omega) (by omega) (by omega)
  set L := max (logHt A J 1 / 3) 10 with hLdef
  have hL : 10 ≤ L := le_max_right _ _
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have main : primeSum (pairGain A J) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ) * R.card / 2) + budget 4) := by
    refine hg hex ω R (fun _ : Unit ↦ y + x) (fun _ ↦ y - x) 4 _ (pairGain A J) (fun _ ↦ 0)
      hω hstable havoid (fun _ ↦ hmem) (by norm_num) (pairGain_finite A J)
      HasPrimeSum.zero.fin ?arch ?loc ?cap
    case arch =>
      intro _ σ
      have e := arch h hX hY hd (sx σ) (sy σ)
      rw [map_add, map_sub]
      exact e.trans (add_le_add le_rfl (le_max_left _ _))
    case loc =>
      intro q σ
      obtain ⟨hloc, hpad⟩ := pair_local (p := q) (x := σ x) (y := σ y) h h2 h3 hX hY hd
        (sx σ) (sy σ)
      simp only [map_add, map_sub]
      exact ⟨fun _ ↦ pairGain A J q, fun _ ↦ ⟨hloc, hpad.le⟩, by simp [hpad]⟩
    case cap =>
      rw [HasPrimeSum.zero.eq]
      linarith
  have h3' : (hex.n : ℝ) * ((2:ℕ):ℝ) / 2 = 3 := by norm_num [n]
  rw [hcard, h3'] at main
  have l3 := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  have ov := overhead
  change _ ≤ L + _
  linarith

/-- OpenAI's global inequality for the cyclic local predicate, from `Spectral.inequality`. -/
public theorem beal_global : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

end BrocardErdos.PairHeight
