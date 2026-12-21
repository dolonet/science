import TourCost

namespace Andreev.ShortTour

/-- Round a positive size up to the next power of sixteen. -/
theorem short_parameters (M : ℕ) (hm : 0 < M) :
    ∃ d B : ℕ, 0 < d ∧ 0 < B ∧ d ≤ 4 * B ∧ B^4 = 2^d ∧ M < 2^d ∧ 2^d ≤ 16*M := by
  let b := Nat.log 16 M + 1
  have power : (2 : ℕ)^(4*b) = 16^b := by
    rw [pow_mul]
    rfl
  refine ⟨4*b, 2^b, Nat.mul_pos (by decide) (Nat.succ_pos _),
    Nat.pow_pos (by decide), Nat.mul_le_mul_left 4 (Nat.lt_two_pow b).le, ?_, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm b 4]
  · rw [power]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) M
  · rw [power]
    change 16^(Nat.log 16 M + 1) ≤ 16*M
    rw [pow_succ, Nat.mul_comm (16^Nat.log 16 M) 16]
    exact Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 16 hm.ne')

end Andreev.ShortTour

#print axioms Andreev.ShortTour.short_parameters
