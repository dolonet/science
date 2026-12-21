import GridRows

namespace Andreev.Lines

theorem grid_budget {s P q k lines : ℕ}
    (hs : 2 ≤ s) (big : 8*(s-1) < P) (count : lines + s*s = 2*s*P)
    (low : P*(s-1) ≤ k) (gap : 2*s*P-s^2+1 ≤ q-k) :
    P*(s-1)+1 ≤ lines ∧ lines + (P*(s-1)+1) + (k-P*(s-1)) ≤ q ∧ k < q := by
  have hsP : s ≤ P := by omega
  have square_le : s*s ≤ s*P := Nat.mul_le_mul_left s hsP
  have twice : 2*s*P = s*P + s*P := by ring
  have degree_step : P*(s-1) + P = s*P := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mul_comm]
  rw [pow_two, ← Nat.eq_sub_of_add_eq count] at gap
  omega

end Andreev.Lines

#print axioms Andreev.Lines.grid_budget
