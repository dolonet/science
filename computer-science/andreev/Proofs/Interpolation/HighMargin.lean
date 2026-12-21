import HighLog
import HighScale

namespace Andreev.Bit

noncomputable def highMargin (q k : ℕ) : ℝ :=
  min (k : ℝ) (((q : ℝ) - k) / Real.sqrt q)

theorem high_room {q k : ℕ} (hq : 2 ≤ q) :
    highMargin q k ≤ min (k : ℝ) (Real.sqrt q) := by
  refine min_le_min le_rfl ((div_le_iff ?_).mpr ?_)
  · exact Real.sqrt_pos.2 (by exact_mod_cast (show 0 < q by omega))
  · rw [Real.mul_self_sqrt (Nat.cast_nonneg q)]
    exact sub_le_self _ (Nat.cast_nonneg k)

/-- The same hypothesis pays both for signed differences in odd characteristic
and for the earlier construction in characteristics two and three. -/
theorem high_budget {s q k : ℕ} (hq : 2 ≤ q)
    (room : (194016000000 : ℝ) * s * Real.logb 2 q ≤ highMargin q k) :
    (48504000000 : ℝ) * s * Real.logb 2 q ≤ min (k : ℝ) (Real.sqrt q) ∧
    (48504000000 : ℝ) * s * Real.logb 2 q * Real.logb 2 q ≤ (q : ℝ) - k ∧
    ∀ m : ℕ, 2 ≤ s → 1000*m ≤ 12126000000 * (s+1) * (Nat.log 2 q+1) →
      3000 * (m : ℝ) ≤ Real.sqrt q ∧
      1000 * (m : ℝ) * Real.sqrt q + k ≤ q := by
  have lg : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
  have pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2
    (by exact_mod_cast (show 0 < q by omega))
  have scale := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) lg
  have weak : (48504000000 : ℝ) * s * Real.logb 2 q ≤
      194016000000 * s * Real.logb 2 q := by linarith
  have first := room.trans (high_room hq)
  have gap := (le_div_iff pos).mp (le_min_iff.mp room).2
  refine ⟨weak.trans first, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (high_log hq)
      (by positivity : 0 ≤ (48504000000 : ℝ) * s * Real.logb 2 q)) ?_
    convert gap using 1
    ring
  · intro m hs size
    have val := high_scale hs hq size
    exact ⟨by linarith [(le_min_iff.mp first).2],
      le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_right (val.trans weak) pos.le).trans gap)⟩

#print axioms high_room
#print axioms high_budget

end Andreev.Bit
