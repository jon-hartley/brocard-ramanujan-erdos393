module

public import BrocardErdos.PairHeight
import all BrocardErdos.PairHeight
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Beal.Jets.Peel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A height bound for an arbitrary coprime triple

`PairHeight.pair_height` treats `A + 1 = J`. Here the third term `C` is arbitrary.
At primes not dividing `C` the two square roots `y ± x` are units and the pair's local
analysis applies unchanged. At primes dividing `C` we use OpenAI's peeling lemma (or, at
`p = 2` with `v₂(C) = 1`, a direct norm argument) and the inactive clause, which costs
`min 0 (v/3 - 1)` at `p ≥ 5`. At `p = 2, 3` we only claim a constant `-3`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard.Three
open BrocardErdos.PairHeight
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J C : ℕ}

/-- Cost of a prime dividing `C` to multiplicity `k` (for `p ≥ 5`). -/
@[expose] public def costC (k : ℕ) : ℝ := if k = 0 then 0 else min 0 ((k:ℝ)/3 - 1)

/-- Per-prime gain for the triple: the pair gains on `A` and `J`, the inactive cost on `C`,
    and a flat `-3` at the primes 2 and 3. -/
@[expose] public def contribution3 (A J C : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val = 2 ∨ p.val = 3 then -3 else
    pgain p true (A.factorization p.val) + pgain p false (J.factorization p.val) +
      costC (C.factorization p.val)

public lemma finite_contribution3 (A J C : ℕ) (hA : 0 < A) (hJ : 0 < J) (hC : 0 < C) :
    (contribution3 A J C).HasFiniteSupport := by
  refine (HasPrimeSum.factorization (A*J*C*6)).fin.subset ?_
  intro p hp
  by_contra he
  simp only [Function.mem_support, ne_eq, not_not] at he
  apply hp
  have h6 : A*J*C*6 ≠ 0 := by positivity
  have hz : (A*J*C*6).factorization p.val = 0 := by
    have := he; simpa using this
  have hdv : ¬ p.val ∣ A*J*C*6 := by
    intro hd; exact (p.property.factorization_pos_of_dvd h6 hd).ne' hz
  have h2 : p.val ≠ 2 := fun e => hdv (e ▸ ⟨A*J*C*3, by ring⟩)
  have h3 : p.val ≠ 3 := fun e => hdv (e ▸ ⟨A*J*C*2, by ring⟩)
  have zA : A.factorization p.val = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun d => hdv (d.trans ⟨J*C*6, by ring⟩)
  have zJ : J.factorization p.val = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun d => hdv (d.trans ⟨A*C*6, by ring⟩)
  have zC : C.factorization p.val = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun d => hdv (d.trans ⟨A*J*6, by ring⟩)
  simp [contribution3, h2, h3, zA, zJ, zC, costC, pgain]

/-! ## Local estimates -/

/-- A unit integer has a loss-free square-root jet, up to the wild constant. -/
lemma unitInput (hX : X.natAbs = A) (hA : 0 < A) (pa : A.factorization p.val = 0)
    (hx : x^2 = X) : JExact x 0 (0 - w p) := by
  have hh := int_exact p hX hA
  rw [pa, Nat.cast_zero] at hh
  have hu : JExact (x^2) 0 (0-0) := by
    rw [hx, sub_zero]
    exact (JBound.intCast X).exact hh.val
  simpa using hu.of_pow (two p)

/-- `(y+x)(y-x) = C` as an exact `p`-adic statement. -/
lemma prod_exact (h : PrimitiveSum A J C) (hd : Y - X = C) (hx : x^2 = X) (hy : y^2 = Y) :
    JExact ((y+x)*(y-x)) (C.factorization p.val) ((C.factorization p.val : ℝ) - 1) := by
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx, sq_sub_sq] at hc
  exact hc

lemma zero_of_coprime {N K : ℕ} (hK : p.val ∣ K) (hp : K.Coprime N) :
    N.factorization p.val = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hn
  exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)

/-- Inactive estimate from exact valuations and a common loss `D`. -/
lemma inactive_of {r t : PadicAlgCl p.val} {a b D : ℝ}
    (hr : JExact r a (a - D)) (ht : JExact t b (b - D)) (hD : 0 ≤ D) :
    hex.Local p 4 (r/t) (min (-hex.vd p.val) (hex.vd p.val - hex.wild p.val - D + |a - b|/3)) := by
  have hq := hr.div_loss ht
  refine .inactive hq hD ?_
  simp [n]

/-- Units: both `y ± x` are units and the ratio has loss at most `1 + w`. -/
lemma unit_case (hr : VExact p.val (y+x) 0) (ht : VExact p.val (y-x) 0)
    (hxb : JBound x 0 (-1 - w p)) (hyb : JBound y 0 (-1 - w p)) :
    hex.Local p 4 ((y+x)/(y-x)) (min (-hex.vd p.val) (hex.vd p.val - hex.wild p.val - (1 + w p))) ∧
      hex.padMin (y+x) (y-x) = 0 := by
  have e1 : JExact (y+x) 0 (0 - (1 + w p)) := by
    have := (hyb.add hxb).exact hr; exact this.mono (by linarith)
  have e2 : JExact (y-x) 0 (0 - (1 + w p)) := by
    have := (hyb.sub hxb).exact ht; exact this.mono (by linarith)
  refine ⟨?_, by rw [padMin, hr.padVal, ht.padVal, min_self, mul_zero]⟩
  have := inactive_of e1 e2 (by linarith [(w_bounds p).1])
  simpa using this

lemma wild_val (q : ℕ) : hex.wild q = if q = 3 then 1 else 0 := by
  rw [wild, show hex.n = 3 from rfl]

lemma vd_val (q : ℕ) : hex.vd q = if q = 3 then 1/2 else 0 := by
  rw [show hex.vd q = hex.wild q / 2 from rfl, wild_val]; split_ifs <;> norm_num

lemma bound_min {a b c : ℝ} (ha : -3 ≤ a + c) (hb : -3 ≤ b + c) : -3 ≤ min a b + c := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

/-- The key local statement: some admissible gain covers `contribution3`. -/
lemma local3 (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y - X = C) (hx : x^2 = X) (hy : y^2 = Y) :
    ∃ G : ℝ, hex.Local p 4 ((y+x)/(y-x)) G ∧ hex.padMin (y+x) (y-x) ≤ cap p ∧
      contribution3 A J C p ≤ G + hex.padMin (y+x) (y-x) := by
  have hw := w_bounds p
  have hc := prod_exact (p := p) h hd hx hy
  by_cases pc : p.val ∣ C
  · -- primes of C
    have pa := zero_of_coprime pc h.ac.symm
    have pj := zero_of_coprime pc h.bc.symm
    have ux := unitInput hX h.a_pos pa hx
    have uy := unitInput hY h.b_pos pj hy
    set m : ℕ := C.factorization p.val with hm
    have m1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.c_pos.ne' pc
    by_cases low : p.val = 2 ∧ m = 1
    · -- p = 2, v₂(C) = 1: both factors have valuation 1/2
      have p2 : p.val = 2 := low.1
      have hw1 : w p = 1 := by simp [w, p2]
      have hmR : (m:ℝ) = 1 := by exact_mod_cast low.2
      rw [hmR] at hc
      have hsum : VExact p.val ((y+x) - (y-x)) 1 := by
        rw [show (y+x) - (y-x) = 2*x by ring]
        have := (two p).mul ux.val; rwa [hw1, add_zero] at this
      obtain ⟨α, hα⟩ := VExact.exists (p := p.val) (show y+x ≠ 0 from fun e => by
        have := hc.val.ne; rw [e, zero_mul] at this; exact this rfl)
      obtain ⟨β, hβ⟩ := VExact.exists (p := p.val) (show y-x ≠ 0 from fun e => by
        have := hc.val.ne; rw [e, mul_zero] at this; exact this rfl)
      have hab : α + β = 1 := (hα.mul hβ).unique hc.val
      have a0 : 0 ≤ α := hα.bound_iff.mp ((uy.bound.add (ux.bound.mono le_rfl le_rfl)).val)
      have b0 : 0 ≤ β := hβ.bound_iff.mp ((uy.bound.sub ux.bound).val)
      have heq : α = β := by
        by_contra hne
        have := (hα.sub_of_ne hβ hne).unique hsum
        rcases le_total α β with hl | hl
        · rw [min_eq_left hl] at this; linarith
        · rw [min_eq_right hl] at this; linarith
      have ha : α = 1/2 := by linarith
      have hb : β = 1/2 := by linarith
      subst ha; subst hb
      have e1 : JExact (y+x) (1/2) (1/2 - 5/2) :=
        ((uy.bound.add ux.bound).exact hα).mono (by rw [hw1]; norm_num)
      have e2 : JExact (y-x) (1/2) (1/2 - 5/2) :=
        ((uy.bound.sub ux.bound).exact hβ).mono (by rw [hw1]; norm_num)
      refine ⟨_, inactive_of e1 e2 (by norm_num), ?_, ?_⟩
      · rw [padMin, hα.padVal, hβ.padVal, cap, hw1]; norm_num [n]
      · rw [padMin, hα.padVal, hβ.padVal, vd_val, wild_val, contribution3,
          if_pos (Or.inl p2), p2, show hex.n = 3 from rfl]
        refine bound_min ?_ ?_ <;> norm_num
    · -- peel: one factor has valuation m - w, the other w
      have hmw : w p < m ∧ w p ≤ m - w p := by
        by_cases p2 : p.val = 2
        · have : 2 ≤ m := by omega
          have hw1 : w p = 1 := by simp [w, p2]
          rw [hw1]; constructor <;> (have : (2:ℝ) ≤ m := by exact_mod_cast this) <;> linarith
        · have hw0 : w p = 0 := by simp [w, p2]
          rw [hw0]; constructor <;> (have : (1:ℝ) ≤ m := by exact_mod_cast m1) <;> linarith
      have hc' : JExact (y^2 - x^2) m (m-1) := by rw [sq_sub_sq]; exact hc
      have hxj : JExact x 0 (0-1) := ux.mono (by linarith)
      have key : ∃ G : ℝ, hex.Local p 4 ((y+x)/(y-x)) G ∧
          G = min (-hex.vd p.val) (hex.vd p.val - hex.wild p.val - 1 + ((m:ℝ) - 2 * w p)/3) ∧
          hex.padMin (y+x) (y-x) = 2/3 * w p := by
        rcases hc'.peel_sq hxj (two p) hmw.1 hmw.2 with ⟨hb, ha⟩ | ⟨ha, hb⟩
        · refine ⟨_, inactive_of ha hb (by norm_num), ?_, ?_⟩
          · congr 2; rw [abs_of_nonpos (by linarith)]; ring
          · rw [padMin, ha.padVal, hb.padVal, min_eq_left (by linarith)]; norm_num [n]
        · refine ⟨_, inactive_of ha hb (by norm_num), ?_, ?_⟩
          · congr 2; rw [abs_of_nonneg (by linarith)]; ring
          · rw [padMin, ha.padVal, hb.padVal, min_eq_right (by linarith)]; norm_num [n]
      obtain ⟨G, hG, hGe, hpad⟩ := key
      refine ⟨G, hG, by rw [hpad, cap], ?_⟩
      rw [hpad, hGe, vd_val, wild_val, contribution3]
      have hm3 : (1:ℝ) ≤ m := by exact_mod_cast m1
      by_cases p23 : p.val = 2 ∨ p.val = 3
      · rw [if_pos p23]
        rcases p23 with p2 | p3
        · rw [show w p = 1 by simp [w, p2], p2]
          refine bound_min ?_ ?_ <;> norm_num <;> linarith
        · rw [show w p = 0 by simp [w, p3], p3]
          refine bound_min ?_ ?_ <;> norm_num <;> linarith
      · rw [if_neg p23]
        push_neg at p23
        rw [show w p = 0 by simp [w, p23.1], if_neg p23.2, if_neg p23.2, pa, pj, ← hm]
        have : m ≠ 0 := by omega
        simp only [pgain, costC, if_true, if_neg this]
        simp
        linarith [min_le_right (0:ℝ) ((m:ℝ)/3 - 1)]
  · -- C is a unit at p: as for the pair
    have pcz := Nat.factorization_eq_zero_of_not_dvd pc
    have hunit : VExact p.val ((y+x)*(y-x)) 0 := by
      have := hc.val; rwa [pcz, Nat.cast_zero] at this
    have hxb := sqrt_coarse (p:=p) hX h.a_pos hx
    have hyb := sqrt_coarse (p:=p) hY h.b_pos hy
    obtain ⟨hr, ht⟩ := unit_factors hunit (hyb.add hxb).val (hyb.sub hxb).val
    have pad0 : hex.padMin (y+x) (y-x) = 0 := by
      rw [padMin, hr.padVal, ht.padVal, min_self, mul_zero]
    by_cases p23 : p.val = 2 ∨ p.val = 3
    · obtain ⟨hl, _⟩ := unit_case hr ht hxb hyb
      refine ⟨_, hl, by rw [pad0, cap]; linarith [hw.1], ?_⟩
      rw [pad0, contribution3, if_pos p23, vd_val, wild_val, add_zero]
      rcases p23 with p2 | p3
      · rw [show w p = 1 by simp [w, p2], p2]; norm_num
      · rw [show w p = 0 by simp [w, p3], p3]; norm_num
    · push_neg at p23
      refine ⟨contribution3 A J C p, ?_, by rw [pad0, cap]; linarith [hw.1], by rw [pad0, add_zero]⟩
      rw [contribution3, if_neg (by push_neg; exact p23), pcz]
      simp only [costC, if_true, add_zero]
      -- the three cases of the pair, with `C` a unit
      have ht' := hyb.sub hxb
      have ht'' := ht'.exact ht
      have near := two_mul_div (sqrt_jet (p:=p) hX h.a_pos hx) ht''
      rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
      have far := two_mul_div (sqrt_jet (p:=p) hY h.b_pos hy) ht''
      rw [show 2*y/(y-x) = (y+x)/(y-x) - -1 by field_simp [ht.ne]; ring] at far
      have g0 : ∀ s, pgain p s 0 = 0 := fun _ => rfl
      have notboth : ¬(p.val ∣ A ∧ p.val ∣ J) := fun ⟨da, dj⟩ =>
        p.property.not_dvd_one (by simpa [h.ab.gcd_eq_one] using Nat.dvd_gcd da dj)
      rcases em (p.val ∣ A) with da | na
      · -- `p` divides `A` only: the near root is pgain_local
        have hJ0 : J.factorization p.val = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun dj => notboth ⟨da, dj⟩
        have hA : 0 < A.factorization p.val := Nat.Prime.factorization_pos_of_dvd p.2 h.a_pos.ne' da
        rw [hJ0, g0, add_zero]
        exact pgain_local true hA (fun e => absurd e p23.2) near
      have hA0 : A.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd na
      rw [hA0, g0, zero_add]
      rcases em (p.val ∣ J) with dj | nj
      · -- `p` divides `J` only: the far root is pgain_local
        exact pgain_local false (Nat.Prime.factorization_pos_of_dvd p.2 h.b_pos.ne' dj)
          (fun e => absurd e p23.2) far
      -- `p` divides none of `A`, `J`, `C`: both roots are units and the ratio is inactive
      have hJ0 : J.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd nj
      have ux := (sqrt_unit hX h.a_pos hx hA0 p23.1).bound
      have uy := (sqrt_unit hY h.b_pos hy hJ0 p23.1).bound
      have ratio : JExact ((y+x)/(y-x)) 0 (0-0) := by
        have q := ((uy.add ux).exact hr).div ((uy.sub ux).exact ht)
        simpa using q
      rw [hJ0, g0]
      exact Local.inactive ratio le_rfl (by norm_num [vd, wild, n, p23.2])

/-! ## The global bound -/

/-- Every integer has a square root in `Qbar`. -/
lemma exists_sq (Z : ℤ) : ∃ z : Qbar, z ^ 2 = Z :=
  IsAlgClosed.exists_pow_nat_eq _ two_pos

public theorem height3 (hg : Global Shape.Local) (h : PrimitiveSum A J C) :
    primeSum (contribution3 A J C) ≤ max (logHt A J C / 3) 10 + 2.333 := by
  have a1 := h.a_pos
  have b1 := h.b_pos
  have c1 := h.c_pos
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := exists_sq X
  obtain ⟨y, hy⟩ := exists_sq Y
  -- the conjugates of `x`, `y` still square to `X`, `Y`
  have sx : ∀ {K : Type} [CommRing K] (σ : Qbar →+* K), σ x ^ 2 = X := fun σ => by
    rw [← map_pow, hx, map_intCast]
  have sy : ∀ {K : Type} [CommRing K] (σ : Qbar →+* K), σ y ^ 2 = Y := fun σ => by
    rw [← map_pow, hy, map_intCast]
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, hcard, hmem, hstable, havoid⟩ := envelope ω hx hy (by omega) (by omega) (by omega)
  set L := max (logHt A J C / 3) 10 with hLdef
  have hL : 10 ≤ L := le_max_right _ _
  have hcap : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have l2' : log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have main : primeSum (contribution3 A J C) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ) * R.card / 2) + budget 4) := by
    refine hg hex ω R (fun _ : Unit ↦ y + x) (fun _ ↦ y - x) 4 _ (contribution3 A J C) cap
      hω hstable havoid (fun _ ↦ hmem) (by norm_num)
      (finite_contribution3 A J C h.a_pos h.b_pos h.c_pos) hcap.fin ?arch ?loc ?cap
    case arch =>
      intro _ σ
      have e := arch h hX hY hd (sx σ) (sy σ)
      rw [map_add, map_sub]
      exact e.trans (add_le_add le_rfl (le_max_left _ _))
    case loc =>
      intro q σ
      obtain ⟨G, hG, hpad, hle⟩ := local3 (p := q) (x := σ x) (y := σ y) h hX hY hd (sx σ) (sy σ)
      simp only [map_add, map_sub]
      exact ⟨fun _ ↦ contribution3 A J C q - hex.padMin (σ y + σ x) (σ y - σ x),
        fun _ ↦ ⟨hG.mono (by linarith), hpad⟩, by simp⟩
    case cap =>
      rw [hcap.eq]
      linarith
  have h3 : (hex.n : ℝ) * ((2:ℕ):ℝ) / 2 = 3 := by norm_num [n]
  rw [hcard, h3] at main
  have l3 := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  have ov := overhead
  change _ ≤ L + _
  linarith

end OAI.NumberTheory.Beal.Cyclic.Brocard.Three
