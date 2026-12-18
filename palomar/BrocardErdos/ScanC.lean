module

public import BrocardErdos.ScanCore
public import BrocardErdos.ScanCDefs

@[expose] public section

/-!
# Soundness of the Theorem C scan

If `n! = x(x+1)(x+2)`, then `r = x + 1` is a root of `z^3 - z - c` in `F_p` with `c = n! mod p`.
Then `r^p = r`, so the certified identity `u (z^p - z) + v (z^3 - z - c) = 1`, evaluated at `r`,
reads `0 = 1`.
-/

namespace ScanC

section eval
variable {p : ℕ} (r : ZMod p)

/-- Evaluation of a residue triple at `r`. -/
def ev (a : ℕ × ℕ × ℕ) : ZMod p := (a.1 : ZMod p) + (a.2.1 : ZMod p) * r + (a.2.2 : ZMod p) * r^2

theorem ev_mulT {c : ℕ} (hr : r^3 = r + (c : ZMod p)) (a b : ℕ × ℕ × ℕ) :
    ev r (mulT p c a b) = ev r a * ev r b := by
  simp only [ev, mulT, ZMod.natCast_mod]
  push_cast
  linear_combination
    (-((a.2.1:ZMod p)*(b.2.2:ZMod p) + (a.2.2:ZMod p)*(b.2.1:ZMod p) + (a.2.2:ZMod p)*(b.2.2:ZMod p)*r)) * hr

theorem ev_powT {c : ℕ} (hr : r^3 = r + (c : ZMod p)) :
    ∀ (k e : ℕ) (b : ℕ × ℕ × ℕ), e < 2^k → ev r (powT p c k e b) = (ev r b)^e := by
  intro k
  induction k with
  | zero =>
    intro e b he
    have : e = 0 := by simpa using he
    subst this; simp [powT, ev]
  | succ k ih =>
    intro e b he
    by_cases h0 : e = 0
    · subst h0; simp [powT, ev]
    have hrec := ih (e/2) (mulT p c b b) (by rw [pow_succ] at he; omega)
    rw [ev_mulT r hr] at hrec
    have hsplit : e = 2 * (e/2) + e % 2 := (Nat.div_add_mod e 2).symm
    by_cases h1 : e % 2 = 1
    · simp only [powT, h0, h1, beq_iff_eq, ite_false, ite_true]
      try simp only [show (e == 0) = false from by simpa using h0, Bool.false_eq_true, ite_false,
        show (e % 2 == 1) = true from by simpa using h1, ite_true]
      rw [ev_mulT r hr, hrec, ← sq, ← pow_mul]
      conv_rhs => rw [hsplit, h1, pow_succ]
    · have h0' : e % 2 = 0 := by omega
      simp only [powT, show (e == 0) = false from by simpa using h0, Bool.false_eq_true, ite_false,
        show (e % 2 == 1) = false from by simp [h0'], ite_false]
      rw [hrec, ← sq, ← pow_mul]
      conv_rhs => rw [hsplit, h0', add_zero]
end eval

theorem check_sound' {p c u0 u1 u2 v0 v1 : ℕ} (hp : p.Prime) (hp17 : p < 2^17) (hc : c < p)
    (h : check p c u0 u1 u2 v0 v1 = true) (r : ZMod p) (hr : r^3 = r + (c : ZMod p)) : False := by
  -- the `Fact` instance is kept local: with it in scope, numerals in `ZMod p` elaborate through
  -- the field structure, and `ring` no longer matches them with those from the casts below
  have hT : ev r (powT p c 17 p (0, 1, 0)) = r := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [ev_powT r hr 17 p (0,1,0) hp17]
    simp [ev, ZMod.pow_card]
  set t := powT p c 17 p (0, 1, 0) with ht
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [← ht] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have cast1 : ∀ m : ℕ, m % p = 1 → (m : ZMod p) = 1 := by
    intro m hm; rw [← ZMod.natCast_mod, hm, Nat.cast_one]
  have cast0 : ∀ m : ℕ, m % p = 0 → (m : ZMod p) = 0 := by
    intro m hm; rw [← ZMod.natCast_mod, hm, Nat.cast_zero]
  have e0 := cast1 _ h0
  have e1 := cast0 _ h1
  have e2 := cast0 _ h2
  have e3 := cast0 _ h3
  have e4 := cast0 _ h4
  have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hsub1 : ((t.2.1 + p - 1 : ℕ) : ZMod p) = (t.2.1 : ZMod p) - 1 := by
    rw [Nat.cast_sub (by have := hp.one_lt; omega)]; push_cast; rw [hp0]; ring
  have hsubc : ((p - c : ℕ) : ZMod p) = -(c : ZMod p) := by
    rw [Nat.cast_sub hc.le, hp0]; ring
  have hsubp : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le, hp0]; push_cast; ring
  simp only [Nat.cast_add, Nat.cast_mul] at e0 e1 e2 e3 e4
  rw [hsub1, hsubp, hsubc] at *
  simp only [ev] at hT
  have hone : (1 : ZMod p) = 0 := by
    linear_combination (-1)*e0 - r*e1 - r^2*e2 - r^3*e3 - r^4*e4
      + ((u0:ZMod p) + (u1:ZMod p)*r + (u2:ZMod p)*r^2) * hT
      + ((v0:ZMod p) + (v1:ZMod p)*r) * hr
  haveI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero hone


theorem table_ok : (primes.all fun p => ScanCore.primeB p && decide (2 < p) && decide (p < 2 ^ 17)) = true := by
  decide +kernel

theorem okC_sound {n h : ℕ} (hok : okC n (n.factorial % M) h = true) (x : ℕ) :
    n.factorial ≠ x * (x + 1) * (x + 2) := by
  intro he
  simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hi, hchk⟩ := hok
  set p := primes.getD (h % 32) 0 with hpdef
  have hmem : p ∈ primes := by
    rw [hpdef, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have ht := List.all_eq_true.mp table_ok p hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hpr, hp2⟩, hp17⟩ := ht
  have hp : p.Prime := ScanCore.primeB_sound hpr
  haveI : Fact p.Prime := ⟨hp⟩
  have hpM : p ∣ M := by
    have : M = primes.prod := by simp [M, List.prod_eq_foldl]
    rw [this]; exact List.dvd_prod hmem
  rw [Nat.mod_mod_of_dvd _ hpM] at hchk
  refine check_sound' hp hp17 (Nat.mod_lt _ hp.pos) hchk ((x + 1 : ℕ) : ZMod p) ?_
  rw [ZMod.natCast_mod, he]; push_cast; ring

theorem step {k n F tape G n' : ℕ} (hrun : ScanCore.runT M 85 okC k n F tape = some G)
    (hF : F = n.factorial % M) (hlen : n + k = n') :
    G = n'.factorial % M ∧ ∀ i, n ≤ i → i < n' → ∀ x, i.factorial ≠ x * (x + 1) * (x + 2) := by
  obtain ⟨hG, hall⟩ := ScanCore.runT_sound M 85 okC k n F tape G hrun hF
  subst hlen
  refine ⟨hG, fun i h1 h2 x => ?_⟩
  obtain ⟨h, hok⟩ := hall i h1 h2
  exact okC_sound hok x

end ScanC

