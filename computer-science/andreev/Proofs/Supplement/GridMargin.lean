import GridJohnson
import CostJohnson

namespace Andreev.Lines

open DG285.Plane

/-- The strict inequality gives the full lower endpoint of the interval. -/
theorem grid_johnson_room {s P k : ℕ} (hs : 2 ≤ s) (big : 8*(s-1) < P)
    (test : 4 * ((s-1 : ℕ) : ℝ) * Real.sqrt (Real.logb 2 P) < (P : ℝ))
    (low : johnson (P^4) ≤ k) (high : k ≤ P^4 / 3) :
    P*(s-1) ≤ k ∧ 2*s*P-s^2+1 ≤ P^4-k ∧ P^2 ≤ P^4-k := by
  have hp : 2 ≤ P := by omega
  have hq : 2 ≤ P^4 := by
    exact hp.trans (Nat.le_self_pow (by decide : 4 ≠ 0) P)
  have lift : P*(s-1) ≤ johnson (P^4) := by
    apply (Andreev.Cost.johnson_test hq).mpr
    have pos : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    have lg : 0 ≤ Real.logb 2 (P:ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ P by omega))
    have step := mul_self_lt_mul_self (by positivity) test
    rw [← pow_two,← pow_two] at step
    rw [mul_pow,Real.sq_sqrt lg] at step
    rw [Nat.cast_mul,Nat.cast_pow,Real.logb_pow pos]
    convert mul_lt_mul_of_pos_left step (pow_pos pos 2) using 1 <;> push_cast <;> ring
  have bound : 2*s*P < P^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have grow : 2*P^2 ≤ P^4 := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (hp.trans (Nat.le_self_pow (by decide : 2 ≠ 0) P))
  exact ⟨lift.trans low, by omega, by omega⟩

#print axioms grid_johnson_room

end Andreev.Lines
