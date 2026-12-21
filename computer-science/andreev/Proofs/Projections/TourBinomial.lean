import HalfFactorial

namespace Andreev.Cuts

theorem tour_binomial (m j : ℕ) (hj : 0 < j) (high : j < m) :
    (m - 1).factorial * m =
      j * (m - j) * m.choose j * ((j - 1).factorial * (m - j - 1).factorial) := by
  calc
    (m - 1).factorial * m = m.factorial := by
      rw [mul_comm, Nat.mul_factorial_pred (hj.trans high)]
    _ = m.choose j * j.factorial * (m - j).factorial :=
      (Nat.choose_mul_factorial_mul_factorial high.le).symm
    _ = j * (m - j) * m.choose j * ((j - 1).factorial * (m - j - 1).factorial) := by
      rw [← Nat.mul_factorial_pred hj, ← Nat.mul_factorial_pred (Nat.sub_pos_of_lt high)]
      ac_rfl

theorem tour_ratio (m j r : ℕ) (hj : 0 < j) (high : j < m)
    (bound : (m - 1).factorial ≤ r * ((j - 1).factorial * (m - j - 1).factorial)) :
    j * (m - j) * m.choose j ≤ r * m := by
  have scaled := Nat.mul_le_mul_right m bound
  rw [tour_binomial m j hj high] at scaled
  have hpos : 0 < (j - 1).factorial * (m - j - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (r * ((j - 1).factorial * (m - j - 1).factorial)) * m := scaled
    _ = (r * m) * ((j - 1).factorial * (m - j - 1).factorial) := by ac_rfl

end Andreev.Cuts

#print axioms Andreev.Cuts.tour_binomial
#print axioms Andreev.Cuts.tour_ratio
