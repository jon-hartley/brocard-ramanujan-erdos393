module

public import BrocardErdos.TheoremsBC
public import BrocardErdos.TheoremA

@[expose] public section

/-- Corollary E: the only solution of `a! b! = c!` with `1 ≤ a ≤ b ≤ c - 2` and `c - b ≤ 4`
    is `6! 7! = 10!`. -/
theorem corollaryE {a b c : ℕ} (hab : a ≤ b) (hbc : b + 2 ≤ c) (hc4 : c ≤ b + 4)
    (he : a.factorial * b.factorial = c.factorial) : a = 6 ∧ b = 7 ∧ c = 10 := by
  obtain ⟨k, rfl⟩ : ∃ k, c = b + k := ⟨c - b, by omega⟩
  have hasc := Nat.factorial_mul_ascFactorial b k
  have ha : a.factorial = (b+1).ascFactorial k := by
    have := he.trans hasc.symm
    rw [mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b) this
  have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl
  · simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero] at ha
    have h2 : a.factorial = (b+1) * (b+1+1) := by rw [ha]; ring
    rcases erdos_xx1 h2 with rfl | rfl
    · simp [Nat.factorial] at h2; nlinarith
    · simp [Nat.factorial] at h2; nlinarith
  · simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero] at ha
    have h3 : a.factorial = (b+1) * (b+1+1) * (b+1+2) := by rw [ha]; ring
    have mono : ∀ m, m ≤ b → (m+1) * (m+1+1) * (m+1+2) ≤ (b+1) * (b+1+1) * (b+1+2) :=
      fun m hm => Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rcases factorial_three_consecutive h3 with rfl | rfl | rfl | rfl
    · have := mono 3 hab; simp [Nat.factorial] at h3; omega
    · have := mono 4 hab; simp [Nat.factorial] at h3; omega
    · have := mono 5 hab; simp [Nat.factorial] at h3; omega
    · simp [Nat.factorial] at h3
      have hb : b ≤ 7 := by
        by_contra hb; have := mono 8 (by omega); omega
      interval_cases b <;> simp_all
  · simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero] at ha
    have h4 : a.factorial + 1 = (b^2 + 5*b + 5)^2 := by rw [ha]; ring
    rcases (erdos_398 a).mp ⟨_, h4⟩ with rfl | rfl | rfl
    · simp [Nat.factorial] at ha; nlinarith
    · simp [Nat.factorial] at ha; nlinarith
    · simp [Nat.factorial] at ha; nlinarith

