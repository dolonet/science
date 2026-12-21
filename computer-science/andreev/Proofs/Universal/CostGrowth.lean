import FamilyTime

namespace Andreev.Cost

open Andreev.Bit

theorem size_growth (s : CircuitSize) (A g : ℕ) (hs : 2 * A ≤ s.val)
    (lower : s.val ≤ g) (bound : g ≤ A * (s.val * (Nat.log 2 s.val + 1)))
    (realBound : (g : ℝ) ≤ (2 * (A : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val) :
    (g : ℝ)^2 * Real.logb 2 g ≤
      (12 : ℝ) * (A : ℝ)^2 * (s.val : ℝ)^2 * (Real.logb 2 s.val)^3 := by
  have sizeNonzero : s.val ≠ 0 := by have := s.property; omega
  have logSize : Nat.log 2 s.val + 1 ≤ s.val :=
    (Nat.lt_pow_iff_log_lt (by decide : 1 < 2) sizeNonzero).mp (Nat.lt_two_pow s.val)
  have cubic : g ≤ s.val ^ 3 := by
    have factor : A ≤ s.val := by omega
    calc
      g ≤ A * (s.val * (Nat.log 2 s.val + 1)) := bound
      _ ≤ s.val * (s.val * s.val) := Nat.mul_le_mul factor (Nat.mul_le_mul_left _ logSize)
      _ = s.val ^ 3 := by ring
  have sizeTwo : (2 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast s.property
  have gatesTwo : (2 : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast s.property.trans (lower)
  have logGates := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by linarith : 0 < (g : ℝ))
    (by exact_mod_cast cubic : (g : ℝ) ≤ (s.val : ℝ)^3)
  rw [Real.logb_pow (by linarith : 0 < (s.val : ℝ))] at logGates
  have logGatesNonneg : 0 ≤ Real.logb 2 (g : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have square := pow_le_pow_left (by positivity : 0 ≤ (g : ℝ)) (realBound) 2
  calc
    _ ≤ ((2 * (A : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val)^2 *
        (3 * Real.logb 2 s.val) := by
      exact mul_le_mul square logGates logGatesNonneg (sq_nonneg _)
    _ = _ := by ring

theorem gate_growth (u : UniversalFamily) (s : CircuitSize) (hs : 2 * u.factor ≤ s.val) :
    (u.gates s : ℝ)^2 * Real.logb 2 (u.gates s) ≤
      (12 : ℝ) * (u.factor : ℝ)^2 * (s.val : ℝ)^2 * (Real.logb 2 s.val)^3 := by
  exact size_growth s u.factor (u.gates s) hs (u.lower s) (u.size s) (family_bound u s)

#print axioms Andreev.Cost.size_growth
#print axioms Andreev.Cost.gate_growth

end Andreev.Cost
