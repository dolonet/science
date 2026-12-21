import SmallRoom
import Mathlib.Data.Nat.Log

namespace Andreev.Bit

/-- At small characteristic the binary logarithmic gap pays for the trace
construction's rows at the enlarged cap. -/
theorem wide_small {p h m j k : ℕ} (hp : 2 ≤ p) (hsmall : p ≤ 3) (hm : 0 < m)
    (hs : (200 : ℝ) * (↑(6*m : ℕ) : ℝ) ≤ Real.sqrt (p^h : ℕ))
    (hd : 6*m ≤ j/3) (hu : j ≤ p^h/3) (inc : j ≤ k)
    (gap : 64 * m * Nat.log 2 (p^h) + k ≤ p^h) :
    2 < h ∧ 7*m ≤ p^((h-1)/2) ∧ (p-1)*(7*m) ≤ k+1 ∧
      h*((p-1)*(7*m)) + m + k ≤ p^h := by
  obtain ⟨height, split, degree, _⟩ := Andreev.Trace.small_room hp hsmall hm hs hd hu
  refine ⟨height, split, degree.trans (Nat.add_le_add_right inc 1), ?_⟩
  have heightLog : h ≤ Nat.log 2 (p^h) :=
    Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left hp h)
  have weight : (p-1)*(7*m) ≤ 14*m := calc
    _ ≤ 2*(7*m) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have overhead : h*((p-1)*(7*m)) + m ≤ 64 * m * Nat.log 2 (p^h) := calc
    _ ≤ h*(14*m) + h*m :=
      Nat.add_le_add (Nat.mul_le_mul_left h weight) (Nat.le_mul_of_pos_left _ (by omega))
    _ = 15*m*h := by ring
    _ ≤ 64*m*Nat.log 2 (p^h) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) heightLog
  exact (Nat.add_le_add_right overhead k).trans gap

end Andreev.Bit

#print axioms Andreev.Bit.wide_small
