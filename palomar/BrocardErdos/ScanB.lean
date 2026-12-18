module

public import BrocardErdos.ScanCore
public import BrocardErdos.ScanBDefs

@[expose] public section

/-!
# Kernel check for Theorem B: `4 n! + 1` is not a square for `8 ≤ n < 10^6`

Each prime `p` in `primes` (all just above `10^6`) comes with a non-residue `g`, checked once by
Euler's criterion. At each `n` the hint names a prime and gives `w ≢ 0` with
`w^2 ≡ g (4 n! + 1) (mod p)`. If `4 n! + 1 = y^2`, then `g ≡ (w/y)^2` would be a square.
Since `n! = x (x+1)` gives `4 n! + 1 = (2x+1)^2`, that equation is impossible.
-/

namespace ScanB

/-- Every prime is prime, odd, and has its non-residue certified by Euler's criterion. -/
theorem table_ok : ((List.range primes.length).all fun i =>
    let p := primes.getD i 0
    let g := nonres.getD i 0
    ScanCore.primeB p && decide (2 < p) &&
      ScanCore.powMod p 21 (g % p) ((p - 1) / 2) == p - 1) = true := by
  decide +kernel

theorem okB_sound {n h : ℕ} (hok : okB n (n.factorial % M) h = true) (x : ℕ) :
    n.factorial ≠ x * (x + 1) := by
  intro he
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  obtain ⟨hi, hw0, hw⟩ := hok
  set i := h % 32
  set p := primes.getD i 0 with hpdef
  set g := nonres.getD i 0 with hgdef
  have ht := List.all_eq_true.mp table_ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨hpr, hp2⟩, heul⟩ := ht
  have hp : p.Prime := ScanCore.primeB_sound hpr
  haveI : Fact p.Prime := ⟨hp⟩
  have hmem : p ∈ primes := by
    rw [hpdef, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hpM : p ∣ M := by
    have : M = primes.prod := by simp [M, List.prod_eq_foldl]
    rw [this]; exact List.dvd_prod hmem
  rw [Nat.mod_mod_of_dvd _ hpM] at hw
  have hp21 : p < 2 ^ 21 := by
    have := hpr; simp only [ScanCore.primeB, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
  rw [ScanCore.powMod_eq p 21 _ _ (by omega)] at heul
  -- g is not a square mod p
  have hg : (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have h1 := congrArg (fun t : ℕ => (t : ZMod p)) heul
    simp only [ZMod.natCast_mod, Nat.cast_pow] at h1
    rw [h1, Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
    all_goals first | exact rfl | simp [hpdef, hgdef]
  -- in ZMod p: w^2 = g (2x+1)^2 with w ≠ 0
  have hwz : ((h / 32 : ℕ) : ZMod p) ^ 2 = (g : ZMod p) * ((2 * x + 1 : ℕ) : ZMod p) ^ 2 := by
    have h1 := congrArg (fun t : ℕ => (t : ZMod p)) hw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1
    rw [sq, h1, he]; push_cast; ring
  have hw0' : ((h / 32 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; exact hw0 (Nat.mod_eq_zero_of_dvd hd)
  have hy0 : ((2 * x + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro hy; rw [hy] at hwz; simp at hwz; exact hw0' hwz
  refine ScanCore.not_square_of_euler hp2 hg (((h / 32 : ℕ) : ZMod p) / ((2 * x + 1 : ℕ) : ZMod p)) ?_
  rw [div_pow, hwz, mul_div_assoc, div_self (pow_ne_zero 2 hy0), mul_one]

/-- One certified stretch of the scan, in the form used to chain the parts. -/
theorem step {k n F tape G n' : ℕ} (hrun : ScanCore.runT M 25 okB k n F tape = some G)
    (hF : F = n.factorial % M) (hlen : n + k = n') :
    G = n'.factorial % M ∧ ∀ i, n ≤ i → i < n' → ∀ x, i.factorial ≠ x * (x + 1) := by
  obtain ⟨hG, hall⟩ := ScanCore.runT_sound M 25 okB k n F tape G hrun hF
  subst hlen
  refine ⟨hG, fun i h1 h2 x => ?_⟩
  obtain ⟨h, hok⟩ := hall i h1 h2
  exact okB_sound hok x

end ScanB

