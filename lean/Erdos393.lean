import TheoremsBC
import Erdos398Pure

/-!
# Erdős Problem #393: the first two levels

Erdős and Graham let `f(n)` be the least `m ≥ 1` such that `n! = a₁ ⋯ a_t` with integers
`a₁ < ⋯ < a_t = a₁ + m` (erdosproblems.com/393). So `f(n) ≤ m` exactly when `n!` is the product
of a set of at least two integers lying in some window `[a, a + m]`. We call that
`SpreadProduct n.factorial m` and prove:

* `spread_one`:  `SpreadProduct n! 1 ↔ n = 2 ∨ n = 3`   (so `f(n) = 1` iff `n ∈ {2, 3}`);
* `spread_two`:  `SpreadProduct n! 2 ↔ 2 ≤ n ∧ n ≤ 7`   (so `f(n) = 2` iff `n ∈ {4, 5, 6, 7}`);
* `f_ge_three`:  for `n ≥ 8`, no window of width 2 works, i.e. `f(n) ≥ 3`.
-/

open Finset

/-- `N` is a product of at least two distinct integers lying in a window `[a, a + m]`. -/
def SpreadProduct (N m : ℕ) : Prop :=
  ∃ s : Finset ℕ, 2 ≤ s.card ∧ (∏ x ∈ s, x) = N ∧ ∃ a, s ⊆ Icc a (a + m)

/-- A subset of `[a, a+2]` with at least two elements is one of four sets. -/
lemma window_two {s : Finset ℕ} {a : ℕ} (hs : s ⊆ Icc a (a+2)) (hc : 2 ≤ s.card) :
    s = {a, a+1} ∨ s = {a+1, a+2} ∨ s = {a, a+2} ∨ s = {a, a+1, a+2} := by
  have hmem : ∀ x ∈ s, x = a ∨ x = a+1 ∨ x = a+2 := by
    intro x hx; have := mem_Icc.mp (hs hx); omega
  have pair : ∀ u v : ℕ, u ≠ v → s ⊆ {u, v} → s = {u, v} := fun u v huv hsub =>
    eq_of_subset_of_card_le hsub (by rw [card_pair huv]; exact hc)
  have single : ∀ u : ℕ, ¬ s ⊆ {u} := fun u hsub => by
    have := card_le_card hsub; rw [card_singleton] at this; omega
  by_cases h0 : a ∈ s <;> by_cases h1 : a+1 ∈ s <;> by_cases h2 : a+2 ∈ s
  · right; right; right
    apply Subset.antisymm
    · intro x hx; rcases hmem x hx with rfl | rfl | rfl <;> simp
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  · left; apply pair _ _ (by omega)
    intro x hx; rcases hmem x hx with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hx h2
  · right; right; left; apply pair _ _ (by omega)
    intro x hx; rcases hmem x hx with rfl | rfl | rfl
    · simp
    · exact absurd hx h1
    · simp
  · exfalso; apply single a
    intro x hx; rcases hmem x hx with rfl | rfl | rfl
    · simp
    · exact absurd hx h1
    · exact absurd hx h2
  · right; left; apply pair _ _ (by omega)
    intro x hx; rcases hmem x hx with rfl | rfl | rfl
    · exact absurd hx h0
    · simp
    · simp
  · exfalso; apply single (a+1)
    intro x hx; rcases hmem x hx with rfl | rfl | rfl
    · exact absurd hx h0
    · simp
    · exact absurd hx h2
  · exfalso; apply single (a+2)
    intro x hx; rcases hmem x hx with rfl | rfl | rfl
    · exact absurd hx h0
    · exact absurd hx h1
    · simp
  · exfalso
    have : s = ∅ := by
      apply eq_empty_of_forall_notMem; intro x hx
      rcases hmem x hx with rfl | rfl | rfl <;> contradiction
    rw [this] at hc; simp at hc

theorem spread_two (n : ℕ) : SpreadProduct n.factorial 2 ↔ 2 ≤ n ∧ n ≤ 7 := by
  constructor
  · rintro ⟨s, hc, hp, a, hs⟩
    rcases window_two hs hc with rfl | rfl | rfl | rfl
    · rw [prod_pair (by omega)] at hp
      rcases erdos_xx1 hp.symm with h | h <;> omega
    · rw [prod_pair (by omega)] at hp
      rcases erdos_xx1 (x := a+1) (by rw [← hp]) with h | h <;> omega
    · rw [prod_pair (by omega)] at hp
      have hb : n.factorial + 1 = (a+1)^2 := by rw [← hp]; ring
      rcases (erdos_398 n).mp ⟨a+1, hb⟩ with h | h | h <;> omega
    · rw [prod_insert (by simp), prod_pair (by omega), ← mul_assoc] at hp
      rcases factorial_three_consecutive hp.symm with h | h | h | h <;> omega
  · rintro ⟨h2, h7⟩
    interval_cases n
    · exact ⟨{1, 2}, by decide, by decide, 1, by decide⟩
    · exact ⟨{2, 3}, by decide, by decide, 2, by decide⟩
    · exact ⟨{4, 6}, by decide, by decide, 4, by decide⟩
    · exact ⟨{10, 12}, by decide, by decide, 10, by decide⟩
    · exact ⟨{8, 9, 10}, by decide, by decide, 8, by decide⟩
    · exact ⟨{70, 72}, by decide, by decide, 70, by decide⟩

theorem spread_one (n : ℕ) : SpreadProduct n.factorial 1 ↔ n = 2 ∨ n = 3 := by
  constructor
  · rintro ⟨s, hc, hp, a, hs⟩
    have hs' : s = {a, a+1} := by
      have hmem : ∀ x ∈ s, x = a ∨ x = a+1 := by
        intro x hx; have := mem_Icc.mp (hs hx); omega
      have hsub : s ⊆ {a, a+1} := by
        intro x hx; rcases hmem x hx with rfl | rfl <;> simp
      exact eq_of_subset_of_card_le hsub (by rw [card_pair (by omega)]; exact hc)
    subst hs'
    rw [prod_pair (by omega)] at hp
    exact erdos_xx1 hp.symm
  · rintro (rfl | rfl)
    · exact ⟨{1, 2}, by decide, by decide, 1, by decide⟩
    · exact ⟨{2, 3}, by decide, by decide, 2, by decide⟩

theorem f_ge_three {n : ℕ} (hn : 8 ≤ n) : ¬ SpreadProduct n.factorial 2 := by
  rw [spread_two]; omega

#print axioms spread_one
#print axioms spread_two
#print axioms f_ge_three
