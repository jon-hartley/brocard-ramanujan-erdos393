module

public import BrocardErdos.WindowFinal

@[expose] public section

/-!
# Erdős Problem #393: `f(n) / n → 1`

`f n` is the least `K` such that `n!` is a product of at least two distinct integers in some
interval `[a, a + K]` with `a ≥ 1`. (Erdős's `f(n)` asks for `n! = a₁ ⋯ a_t` with
`a₁ < ⋯ < a_t = a₁ + m`; taking `a = a₁` and `K = m` shows the two minima agree.)
-/

open Filter Topology Finset

namespace Erdos393Limit

def IsWindow (n K : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (a : ℕ), 1 ≤ a ∧ 2 ≤ S.card ∧ (∀ x ∈ S, a ≤ x ∧ x ≤ a + K) ∧
    ∏ x ∈ S, x = n.factorial

noncomputable def f (n : ℕ) : ℕ := sInf {K | IsWindow n K}

lemma window_trivial (n : ℕ) (hn : 3 ≤ n) : IsWindow n (n - 2) := by
  refine ⟨Ico 2 (n + 1), 2, by norm_num, ?_, ?_, ?_⟩
  · rw [Nat.card_Ico]; omega
  · intro x hx; rw [mem_Ico] at hx; omega
  · have h := prod_Ico_id_eq_factorial n
    have h2 := Finset.prod_Ico_consecutive (fun x : ℕ => x) (show 1 ≤ 2 by norm_num)
      (show 2 ≤ n + 1 by omega)
    rw [← h, ← h2]; simp

lemma f_le (n : ℕ) (hn : 3 ≤ n) : f n ≤ n - 2 := Nat.sInf_le (window_trivial n hn)

lemma f_ge (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (1 - ε) * n ≤ f n := by
  obtain ⟨N, hN⟩ := WindowFinal.window_ratio ε hε
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  have hne : {K | IsWindow n K}.Nonempty := ⟨n - 2, window_trivial n (by omega)⟩
  obtain ⟨S, a, ha, hc, hS, hp⟩ := Nat.sInf_mem hne
  exact hN n (by omega) S a (f n) ha hc hS hp

/-- **Erdős Problem #393, order of growth:** `f(n) / n → 1`. -/
theorem f_div_tendsto_one : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (f_ge (ε / 2) (by positivity))
  refine ⟨max N 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlow := hN n (le_of_max_le_left hn)
  have hup : (f n : ℝ) ≤ n := by exact_mod_cast (f_le n hn3).trans (Nat.sub_le n 2)
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnpos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnpos]; nlinarith

end Erdos393Limit

