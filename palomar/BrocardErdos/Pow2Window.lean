module

public import BrocardErdos.GapLemmas

@[expose] public section

/-!
# Windows for `(2^r)!`

If `n = 2^r` and `n!` is a product of distinct integers in `[a, b]` with `b − a ≤ n − 3`,
then `b ≥ 2n` and `a ≥ n + 3`: a window narrower than the trivial one `[2, n]` lies
entirely above `n`. Proof: such a window forces `2 ∣ choose b n` (via `d! ∣ choose b n`
with `d ≥ 2`), and by Kummer's theorem `choose (2^r + j) (2^r)` is odd for `j < 2^r`.
-/

open Finset Nat

namespace Pow2Window

lemma choose_odd (r j : ℕ) (hj : j < 2 ^ r) : padicValNat 2 (choose (2 ^ r + j) (2 ^ r)) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat_choose (b := Nat.log 2 (2 ^ r + j) + 1) (by omega) (Nat.lt_succ_self _)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  simp only [Nat.add_sub_cancel_left, not_le]
  rcases le_or_gt i r with hir | hir
  · have h1 : 2 ^ r % 2 ^ i = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hir)
    rw [h1, zero_add]; exact Nat.mod_lt _ (by positivity)
  · have hri : 2 ^ r < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) hir
    rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt (lt_trans hj hri)]
    have : 2 ^ (r + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hir
    rw [pow_succ] at this; omega

theorem fact_dvd_choose {n a b d : ℕ} (S : Finset ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hprod : ∏ x ∈ S, x = n !) (hd : d + 1 + (b - a) = n) :
    n ≤ b ∧ d ! ∣ choose b n := by
  set I := Ico a (b + 1) with hI
  have hsub : S ⊆ I := fun x hx => by
    rw [hI, Finset.mem_Ico]; have := hS x hx; omega
  have hdvd : n ! ∣ ∏ x ∈ I, x := hprod ▸ Finset.prod_dvd_prod_of_subset S I id hsub
  have hsplit := GapLemmas.prod_window a b ha (by omega)
  have hmain : (a - 1)! * n ! ∣ b ! := hsplit ▸ Nat.mul_dvd_mul_left _ hdvd
  have hnb : n ≤ b := by
    by_contra h; push Not at h
    have h1 : b ! < n ! := (Nat.factorial_lt (by omega)).mpr h
    have h2 : n ! ≤ b ! := Nat.le_of_dvd (Nat.factorial_pos b) (dvd_trans (Dvd.intro_left _ rfl) hmain)
    omega
  refine ⟨hnb, ?_⟩
  set j := b - n with hj
  have haj : a - 1 = j + d := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hnb
  have hjd : j ! * d ! ∣ (j + d)! := Nat.factorial_mul_factorial_dvd_factorial_add j d
  have h3 : (n ! * j !) * d ! ∣ (n ! * j !) * choose b n := by
    have : (n ! * j !) * d ! ∣ n ! * (a - 1)! := by
      rw [haj, mul_assoc]; exact Nat.mul_dvd_mul_left _ hjd
    have h4 : n ! * (a - 1)! ∣ b ! := by rw [mul_comm]; exact hmain
    have h5 : b ! = (n ! * j !) * choose b n := by rw [← hc]; ring
    exact h5 ▸ this.trans h4
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3

/-- **Windows for `(2^r)!`.** A window narrower than `n − 2` lies in `[n + 3, ∞)` and ends at or
above `2n`. -/
theorem pow2_window (r a b : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hprod : ∏ x ∈ S, x = (2 ^ r)!) (hw : b - a + 3 ≤ 2 ^ r) :
    2 * 2 ^ r ≤ b ∧ 2 ^ r + 3 ≤ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := 2 ^ r with hn
  set d := n - 1 - (b - a) with hd
  obtain ⟨hnb, hdc⟩ := fact_dvd_choose S ha hab hS hprod (show d + 1 + (b - a) = n by omega)
  have h2d : 2 ∣ d ! := Nat.dvd_factorial (by norm_num) (by omega)
  have h2c : 2 ∣ choose b n := h2d.trans hdc
  have hcne : choose b n ≠ 0 := (Nat.choose_pos hnb).ne'
  have hv : 1 ≤ padicValNat 2 (choose b n) := one_le_padicValNat_of_dvd hcne h2c
  have hjn : n ≤ b - n := by
    by_contra hlt; push Not at hlt
    have := choose_odd r (b - n) hlt
    rw [show 2 ^ r + (b - n) = b by omega, ← hn] at this
    omega
  constructor <;> omega

end Pow2Window

