import Mathlib
import ScanDefs

/-!
# Kernel-checked scans over factorials

A scan walks `n = lo, lo+1, …`, carrying `F = n! mod M`, and at each step evaluates a Boolean test
`ok n F h` with a hint `h` taken from a list. `runH_sound` turns a successful run into the statement
that the test passed at every `n` with `F = n! mod M`. `primeB` is a trial-division primality test,
and `powMod` is binary exponentiation modulo `p`; both have soundness lemmas.
-/

namespace ScanCore

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.mem_range'_1] at h
  obtain ⟨⟨h2, h21⟩, hd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hle hdvd => ?_⟩
  have hsq : m * m ≤ p := (Nat.le_sqrt.mp hle)
  have hm1448 : m < 2 + 1448 := by
    by_contra hc; push_neg at hc
    have : 1450 * 1450 ≤ m * m := Nat.mul_le_mul hc hc
    omega
  rcases hd m ⟨hm, hm1448⟩ with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

theorem runT_sound (M w : ℕ) (ok : ℕ → ℕ → ℕ → Bool) :
    ∀ (k n F tape G : ℕ), runT M w ok k n F tape = some G → F = n.factorial % M →
      G = (n + k).factorial % M ∧
      ∀ i, n ≤ i → i < n + k → ∃ h, ok i (i.factorial % M) h = true := by
  intro k
  induction k with
  | zero =>
    intro n F tape G hrun hF
    simp only [runT, Option.some.injEq] at hrun
    exact ⟨by simpa [← hrun] using hF, fun i h1 h2 => by omega⟩
  | succ k ih =>
    intro n F tape G hrun hF
    simp only [runT] at hrun
    split_ifs at hrun with hok
    have hF' : F * (n + 1) % M = (n + 1).factorial % M := by
      rw [hF, Nat.mod_mul_mod, Nat.factorial_succ, Nat.mul_comm]
    obtain ⟨hG, hall⟩ := ih (n + 1) _ _ G hrun hF'
    refine ⟨by rw [hG]; congr 2; ring, fun i h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨_, hF ▸ hok⟩
    · exact hall i hlt (by omega)

theorem powMod_eq (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k → powMod p k b e = b ^ e % p := by
  intro k
  induction k with
  | zero => intro b e he; simp at he; subst he; simp [powMod]
  | succ k ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    have hr := ih (b * b % p) (e / 2) (by rw [pow_succ] at he; omega)
    have hsq : (b * b % p) ^ (e / 2) % p = b ^ (2 * (e / 2)) % p := by
      rw [Nat.pow_mod, pow_mul, sq, Nat.pow_mod (b * b), Nat.mod_mod]
    simp only [powMod, h0, if_false]
    rw [hr, hsq]
    split_ifs with h1
    · conv_rhs => rw [← Nat.div_add_mod e 2, h1, pow_succ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h1' : e % 2 = 0 := by omega
      conv_rhs => rw [← Nat.div_add_mod e 2, h1', add_zero]

/-- Euler's criterion, the direction we need: if `a^((p-1)/2) ≡ -1 (mod p)` for an odd prime `p`,
then `a` is not a square modulo `p`. -/
theorem not_square_of_euler {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {a : ZMod p}
    (he : a ^ ((p - 1) / 2) = -1) (y : ZMod p) (hy : y ^ 2 = a) : False := by
  have hodd : (p - 1) / 2 * 2 = p - 1 := by
    have : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with h | h
      · omega
      · exact h
    omega
  haveI : Fact (2 < p) := ⟨hp2⟩
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  by_cases hy0 : y = 0
  · subst hy0
    rw [← hy] at he
    have hpos : 0 < (p - 1) / 2 := by omega
    rw [zero_pow (by norm_num), zero_pow (by omega)] at he
    exact (neg_ne_zero.mpr one_ne_zero) he.symm
  · have hf := ZMod.pow_card_sub_one_eq_one hy0
    rw [← hy, ← pow_mul, mul_comm, hodd] at he
    exact hne (he.symm.trans hf)

end ScanCore

#print axioms ScanCore.runT_sound
#print axioms ScanCore.powMod_eq
#print axioms ScanCore.not_square_of_euler
#print axioms ScanCore.primeB_sound
