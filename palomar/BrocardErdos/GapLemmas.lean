module

public import BrocardErdos.TwoAdic

@[expose] public section

/-!
# Two elementary window lemmas for Theorem J(b)

* `kummer_window`: if `n!` is a product of distinct integers in `[a, b]` and
  `d + 1 + (b - a) = n`, then `d! ∣ choose b n`, hence `d ≤ log₂ b + s₂(d)`.
* `count_bound`: `n ≤ #S + (b - a)/2 + log₂ b + 3 + s₂(n)`.
-/

open Finset Nat

namespace GapLemmas

lemma prod_window (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    (a - 1)! * ∏ x ∈ Ico a (b + 1), x = b ! := by
  have h1 := Finset.prod_Ico_consecutive (fun x : ℕ => x) (show 1 ≤ a from ha) hab
  rw [← prod_Ico_id_eq_factorial b, ← h1]
  congr 1
  have := prod_Ico_id_eq_factorial (a - 1)
  rw [Nat.sub_add_cancel ha] at this
  exact this.symm

lemma pv_le_of_dvd {x y : ℕ} (hy : y ≠ 0) (h : x ∣ y) : padicValNat 2 x ≤ padicValNat 2 y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hy).mp ((pow_padicValNat_dvd).trans h)

theorem kummer_window {n a b d : ℕ} (S : Finset ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hprod : ∏ x ∈ S, x = n !) (hd : d + 1 + (b - a) = n) :
    d ≤ Nat.log 2 b + (Nat.digits 2 d).sum := by
  set I := Ico a (b + 1) with hI
  have hsub : S ⊆ I := fun x hx => by
    rw [hI, Finset.mem_Ico]; have := hS x hx; omega
  have hdvd : n ! ∣ ∏ x ∈ I, x := hprod ▸ Finset.prod_dvd_prod_of_subset S I id hsub
  have hsplit := prod_window a b ha (by omega)
  have hmain : (a - 1)! * n ! ∣ b ! := hsplit ▸ Nat.mul_dvd_mul_left _ hdvd
  have hnb : n ≤ b := by
    by_contra h; push Not at h
    have h1 : b ! < n ! := (Nat.factorial_lt (by omega)).mpr h
    have h2 : n ! ≤ b ! := Nat.le_of_dvd (Nat.factorial_pos b) (dvd_trans (Dvd.intro_left _ rfl) hmain)
    omega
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
  have hdc : d ! ∣ choose b n :=
    Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3
  have hcpos : choose b n ≠ 0 := (Nat.choose_pos hnb).ne'
  have hv := pv_le_of_dvd hcpos hdc
  have hlog : padicValNat 2 (choose b n) ≤ Nat.log 2 b := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.factorization_choose_le_log
  have e := TwoAdic.val_factorial d
  omega

lemma v2_prod_le {lo hi : ℕ} (T : Finset ℕ) (hlo : 1 ≤ lo) (hT : ∀ y ∈ T, lo ≤ y ∧ y ≤ hi) :
    padicValNat 2 (∏ y ∈ T, y) ≤ (hi - lo) + Nat.log 2 hi + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.lt_or_ge hi lo with hlt | hge
  · have hT0 : T = ∅ := by
      ext y; simp only [Finset.notMem_empty, iff_false]; intro hy; have := hT y hy; omega
    simp [hT0]
  set I := Ico lo (hi + 1) with hI
  have hsub : T ⊆ I := fun x hx => by
    rw [hI, Finset.mem_Ico]; have := hT x hx; omega
  have hdvd : (∏ y ∈ T, y) ∣ ∏ x ∈ I, x := Finset.prod_dvd_prod_of_subset T I id hsub
  have hIpos : (∏ x ∈ I, x) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro x hx; rw [hI, Finset.mem_Ico] at hx; omega
  have hsplit := prod_window lo hi hlo (by omega)
  have hv1 := pv_le_of_dvd hIpos hdvd
  have hv2 : padicValNat 2 ((lo - 1)!) + padicValNat 2 (∏ x ∈ I, x) = padicValNat 2 (hi !) := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) hIpos, hsplit]
  have e2 := TwoAdic.val_factorial hi
  have e3 := TwoAdic.val_factorial (lo - 1)
  have d3 := TwoAdic.digitSum_le_log (lo - 1)
  have hl : Nat.log 2 (lo - 1) ≤ Nat.log 2 hi := Nat.log_mono_right (by omega)
  omega

theorem count_bound {n a b : ℕ} (S : Finset ℕ) (ha : 1 ≤ a)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hprod : ∏ x ∈ S, x = n !) :
    n ≤ S.card + (b - a) / 2 + Nat.log 2 b + 3 + (Nat.digits 2 n).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set E := S.filter (fun x => 2 ∣ x) with hE
  set O := S.filter (fun x => ¬ 2 ∣ x) with hO
  have hsplit : (∏ x ∈ E, x) * ∏ x ∈ O, x = n ! := by
    rw [hE, hO, Finset.prod_filter_mul_prod_filter_not]; exact hprod
  have hpos : ∀ x ∈ S, x ≠ 0 := fun x hx => by have := hS x hx; omega
  have hEne : (∏ x ∈ E, x) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro x hx; exact hpos x (Finset.mem_filter.mp hx).1
  have hOne : (∏ x ∈ O, x) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro x hx; exact hpos x (Finset.mem_filter.mp hx).1
  have hO0 : padicValNat 2 (∏ x ∈ O, x) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [Prime.dvd_finsetProd_iff Nat.prime_two.prime]
    rintro ⟨x, hx, h2⟩; exact (Finset.mem_filter.mp hx).2 h2
  -- halve the even factors
  have hEhalf : ∏ x ∈ E, x = 2 ^ E.card * ∏ x ∈ E, x / 2 := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    exact (Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2).symm
  have hinj : Set.InjOn (fun x => x / 2) (E : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
    simp only at hxy; omega
  set T := E.image (fun x => x / 2) with hT
  have hTprod : ∏ x ∈ E, x / 2 = ∏ y ∈ T, y := by rw [hT, Finset.prod_image hinj]
  have hTb : ∀ y ∈ T, (a + 1) / 2 ≤ y ∧ y ≤ b / 2 := by
    intro y hy; rw [hT, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := hS x (Finset.mem_filter.mp hx).1
    omega
  have hTv := v2_prod_le T (show 1 ≤ (a + 1) / 2 by omega) hTb
  have hTne : (∏ y ∈ T, y) ≠ 0 := by rw [← hTprod, ← Nat.pos_iff_ne_zero]; exact Nat.pos_of_ne_zero (by
      rw [Finset.prod_ne_zero_iff]; intro x hx
      have h1 := (Finset.mem_filter.mp hx).2; have h2 := hS x (Finset.mem_filter.mp hx).1; omega)
  have hvn : padicValNat 2 (n !) = E.card + padicValNat 2 (∏ y ∈ T, y) := by
    rw [← hsplit, padicValNat.mul hEne hOne, hO0, add_zero, hEhalf, hTprod,
      padicValNat.mul (by positivity) hTne, padicValNat.prime_pow]
  have hcard : E.card ≤ S.card := Finset.card_filter_le _ _
  have hl : Nat.log 2 (b / 2) ≤ Nat.log 2 b := Nat.log_mono_right (Nat.div_le_self _ _)
  have e := TwoAdic.val_factorial n
  have : b / 2 - (a + 1) / 2 ≤ (b - a) / 2 := by omega
  omega

end GapLemmas

