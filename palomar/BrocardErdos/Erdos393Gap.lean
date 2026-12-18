module

public import BrocardErdos.Erdos393Limit

@[expose] public section

/-!
# Erdős Problem #393: `n − f(n)` is unbounded

If `k! ∣ n + 1` and `r = (n + 1) / k!` is `1` or at least `k + 1`, then
`n! = ∏_{x ∈ [k+1, n+1], x ≠ r} x`, a window of width at most `n − k`.
Taking `n = k! − 1` gives `n − f(n) ≥ k`, so `n − f(n)` is unbounded.
-/

open Finset

namespace Erdos393Gap

open Erdos393Limit

lemma prod_Ico_succ_mul (k n : ℕ) (hkn : k + 1 ≤ n + 2) :
    k.factorial * ∏ x ∈ Ico (k + 1) (n + 2), x = (n + 1).factorial := by
  have h1 := prod_Ico_id_eq_factorial k
  have h2 := prod_Ico_id_eq_factorial (n + 1)
  have h3 := Finset.prod_Ico_consecutive (fun x : ℕ => x) (show 1 ≤ k + 1 by omega) hkn
  rw [← h1, ← h2, ← h3]

/-- The residue-class construction. -/
theorem window_of_dvd (k n r : ℕ) (hk : 3 ≤ k) (hr : n + 1 = k.factorial * r)
    (hr' : r = 1 ∨ k + 1 ≤ r) : IsWindow n (n - k) := by
  have hkf : k + 2 ≤ k.factorial := by
    have h := Nat.self_le_factorial k
    have h2 : (k - 1).factorial ≥ 2 := by
      have : 2 ≤ k - 1 := by omega
      calc 2 = (2:ℕ).factorial := rfl
        _ ≤ (k - 1).factorial := Nat.factorial_le this
    have : k.factorial = k * (k - 1).factorial := by
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]; simp
    nlinarith
  have hfpos : 0 < k.factorial := Nat.factorial_pos k
  rcases hr' with h1 | h1
  · -- n + 1 = k!
    subst h1
    rw [mul_one] at hr
    refine ⟨Ico (k + 1) (n + 2), k + 1, by omega, ?_, ?_, ?_⟩
    · rw [Nat.card_Ico]; omega
    · intro x hx; rw [mem_Ico] at hx; omega
    · have h := prod_Ico_succ_mul k n (by omega)
      rw [Nat.factorial_succ, ← hr] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · -- r ≥ k + 1: remove r
    have hrle : r ≤ n + 1 := by
      rw [hr]; exact Nat.le_mul_of_pos_left r hfpos
    have hrne : r ≠ n + 1 := by
      intro h; rw [h] at hr; nlinarith
    have hmem : r ∈ Ico (k + 1) (n + 2) := by rw [mem_Ico]; omega
    have hn : k.factorial * (k + 1) ≤ n + 1 := by rw [hr]; exact Nat.mul_le_mul_left _ h1
    have hn2 : 2 * k + 4 ≤ n + 1 := by nlinarith
    refine ⟨(Ico (k + 1) (n + 2)).erase r, k + 1, by omega, ?_, ?_, ?_⟩
    · rw [card_erase_of_mem hmem, Nat.card_Ico]; omega
    · intro x hx; rw [mem_erase, mem_Ico] at hx; omega
    · have h := prod_Ico_succ_mul k n (by omega)
      rw [← mul_prod_erase _ _ hmem] at h
      rw [Nat.factorial_succ, hr] at h
      have hrpos : 0 < r := by omega
      have : (k.factorial * r) * ∏ x ∈ (Ico (k + 1) (n + 2)).erase r, x =
          (k.factorial * r) * n.factorial := by rw [← h]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem f_le_of_dvd (k n r : ℕ) (hk : 3 ≤ k) (hr : n + 1 = k.factorial * r)
    (hr' : r = 1 ∨ k + 1 ≤ r) : f n ≤ n - k :=
  Nat.sInf_le (window_of_dvd k n r hk hr hr')

/-- `f(k! − 1) ≤ k! − 1 − k`. -/
theorem f_factorial_sub_one (k : ℕ) (hk : 3 ≤ k) :
    f (k.factorial - 1) ≤ k.factorial - 1 - k :=
  f_le_of_dvd k _ 1 hk (by have := Nat.factorial_pos k; omega) (Or.inl rfl)

/-- **`n − f(n)` is unbounded**: `f(n) = n − O(1)` is false. -/
theorem gap_unbounded : ∀ C : ℕ, ∃ n, f n + C < n := by
  intro C
  refine ⟨(C + 3).factorial - 1, ?_⟩
  have h := f_factorial_sub_one (C + 3) (by omega)
  have : C + 3 + 2 ≤ (C + 3).factorial := by
    have h1 := Nat.self_le_factorial (C + 3)
    have h2 : (C + 3).factorial = (C + 3) * (C + 2).factorial := Nat.factorial_succ _
    have h3 : 2 ≤ (C + 2).factorial := by
      calc 2 = (2:ℕ).factorial := rfl
        _ ≤ (C + 2).factorial := Nat.factorial_le (by omega)
    nlinarith
  omega

end Erdos393Gap

