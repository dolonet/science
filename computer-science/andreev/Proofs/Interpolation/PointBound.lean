import WideBudget
import FamilyTime

namespace Andreev.Bit

noncomputable def pointBound (q k : ℕ) : ℝ :=
  (1 / Real.logb 2 q) * min (k : ℝ) (min (Real.sqrt q) (((q : ℝ) - k) / Real.logb 2 q))

theorem point_room {q k : ℕ} {a : ℝ} (hq : 2 ≤ q) :
    a ≤ pointBound q k ↔
      a * Real.logb 2 q ≤ min (k : ℝ) (Real.sqrt q) ∧
      a * Real.logb 2 q * Real.logb 2 q ≤ (q : ℝ) - k := by
  have hqReal : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) hqReal
  rw [pointBound, one_div, inv_mul_eq_div, le_div_iff hlog]
  simp only [le_min_iff, le_div_iff hlog, and_assoc]

theorem point_family (u : UniversalFamily) (s : CircuitSize) :
    (48504000000 : ℝ) * (u.gates s : ℝ) ≤
      (97008000000 : ℝ) * u.factor * (((s.val : ℝ) + 2) * Real.logb 2 ((s.val : ℝ) + 2)) := by
  have hs : (2 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast s.property
  have hsPos : (0 : ℝ) < (s.val : ℝ) := by positivity
  have hsGrow : (s.val : ℝ) ≤ (s.val : ℝ) + 2 := by linarith
  have hlogPos : 0 < Real.logb 2 (s.val : ℝ) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hsPos hsGrow
  calc
    _ ≤ 48504000000 * ((2 * (u.factor : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val) :=
      mul_le_mul_of_nonneg_left (family_bound u s) (by norm_num)
    _ = (97008000000 : ℝ) * u.factor * ((s.val : ℝ) * Real.logb 2 s.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hsGrow hlog (le_of_lt hlogPos) (by positivity)) (by positivity)

end Andreev.Bit

#print axioms Andreev.Bit.point_room
#print axioms Andreev.Bit.point_family
