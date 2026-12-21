import CostPower
import CostSpace
import CostJohnson
import FixedFamily

namespace Andreev.Cost

open DG285.Plane

def scale (C : ℕ) := 8 * (32 * (C+1)^2)

/-- A single power of four at the strict cutoff suffices for both a
separate table and a universal table with covering switches. -/
theorem efficient_order (C s : ℕ) (hs : scale C ≤ s) :
    ∃ m : ℕ, 0 < m ∧
      let q := 4^m
      ((q : ℕ) : ℝ) ≤ scale C * (s : ℝ)^2 * Real.logb 2 s ∧
      (C : ℝ) * s ≤ min (johnson q : ℝ) (Real.sqrt q) ∧
      (C : ℝ) * s * Real.logb 2 s ≤ (q : ℝ) - johnson q := by
  let A := 32 * (C+1)^2
  have ha : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  have ss : 2 ≤ s := by change 8*A ≤ s at hs; omega
  obtain ⟨m,hm,low,high,pow⟩ := choose_four ha hs
  let q := 4^m
  have lh : (32:ℝ) * (C+1 : ℝ)^2 * s^2 * Real.logb 2 s ≤ (q:ℝ) := by
    simpa only [q, A, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using low
  obtain ⟨hq,strict,root,room⟩ := sufficient_space ss lh pow
  have gate : C*s ≤ johnson q := (johnson_test hq).mpr (by
    rw [Nat.cast_mul]
    exact strict)
  have gap : 3 * (johnson q:ℝ) ≤ q := by exact_mod_cast DG29.third q hq
  refine ⟨m,hm,?_,le_min (by exact_mod_cast gate) root,?_⟩
  · have eq : ((scale C : ℕ):ℝ) = 8 * (A:ℝ) := by
      change ((8 * A : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [eq]
    exact high
  · change (C:ℝ) * s * Real.logb 2 s ≤ (q:ℝ) - johnson q
    linarith [Nat.cast_nonneg (α := ℝ) (johnson q)]

#print axioms efficient_order

end Andreev.Cost
