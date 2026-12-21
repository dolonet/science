import SortClock
import RotatedWord

namespace Andreev.Direct

theorem compare_digits (j b t : ℕ) (ht : t < 2 ^ j) :
    let u := 2 ^ (j + 1) * b + t
    let v := 2 ^ (j + 1) * b + (t + 2 ^ j)
    u.testBit j = false ∧ v.testBit j = true ∧
      ∀ k : ℕ, k ≠ j → u.testBit k = v.testBit k := by
  dsimp only
  have hv : t + 2 ^ j < 2 ^ (j + 1) := by
    rw [pow_succ]
    omega
  have hu : t < 2 ^ (j + 1) := by omega
  have low : t.testBit j = false := Nat.testBit_lt_two_pow ht
  simp only [Nat.testBit_mul_pow_two_add b hu, Nat.testBit_mul_pow_two_add b hv]
  simp only [Nat.lt_succ_self, if_true, Nat.add_comm t (2 ^ j),
    Nat.testBit_two_pow_add_eq, low, Bool.not_false, true_and]
  intro k hk
  by_cases h : k < j + 1
  · simp only [h, if_true]
    exact (Nat.testBit_two_pow_add_gt (show k < j by omega) t).symm
  · simp [h]

theorem bits_injective {d i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d)
    (same : ∀ k : ℕ, k < d → i.testBit k = j.testBit k) : i = j := by
  have h : i % 2 ^ d = j % 2 ^ d := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_mod_two_pow]
    by_cases hk : k < d
    · rw [same k hk]
    · simp [hk]
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

end Andreev.Direct

#print axioms Andreev.Direct.compare_digits
#print axioms Andreev.Direct.bits_injective
