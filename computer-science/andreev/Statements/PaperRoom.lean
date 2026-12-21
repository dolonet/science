import RealBound
import JohnsonRoom

namespace Andreev.Routing

/-- The real logarithmic bound in the manuscript gives an integral routing budget. -/
theorem explicit_paper_room (C : ℕ) {s q k : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (h : (4 * (C : ℝ)) * s * Real.logb 2 q ≤ min (k : ℝ) (Real.sqrt q)) :
    let L := Nat.log 2 q + 1
    1 ≤ L ∧ q ≤ 2 ^ L ∧ (C * (s + 1) * L) ^ 2 ≤ q ∧ C * (s + 1) * L ≤ k := by
  intro L
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := (by norm_num : (0 : ℝ) < 2).trans_le hqReal
  have hlogOne : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) hqReal
  have hlogNat : (Nat.log 2 q : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le hbase hqPos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
  have hL : (L : ℝ) ≤ 2 * Real.logb 2 q := by
    change (↑(Nat.log 2 q + 1) : ℝ) ≤ _
    push_cast
    linarith
  have hsReal : (s : ℝ) + 1 ≤ 2 * s := by
    exact_mod_cast (show s + 1 ≤ 2 * s by omega)
  have hbudget : ((C * (s + 1) * L : ℕ) : ℝ) ≤ min (k : ℝ) (Real.sqrt q) := calc
    ((C * (s + 1) * L : ℕ) : ℝ) ≤ (C : ℝ) * (2 * s) * (2 * Real.logb 2 q) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsReal (by positivity)) hL
        (by positivity) (by positivity)
    _ = (4 * (C : ℝ)) * s * Real.logb 2 q := by ring
    _ ≤ _ := h
  refine ⟨Nat.succ_le_succ (Nat.zero_le _),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le, ?_, ?_⟩
  · have hsqrt := (le_min_iff.mp hbudget).2
    exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hsqrt
  · exact_mod_cast (le_min_iff.mp hbudget).1

/-- The explicit routing budget provides a witness for the existential formulation. -/
theorem paper_room (C : ℕ) {s q k : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (h : (4 * (C : ℝ)) * s * Real.logb 2 q ≤ min (k : ℝ) (Real.sqrt q)) :
    ∃ L : ℕ, 1 ≤ L ∧ q ≤ 2 ^ L ∧ (C * (s + 1) * L) ^ 2 ≤ q ∧ C * (s + 1) * L ≤ k := by
  exact ⟨Nat.log 2 q + 1, explicit_paper_room C hs hq h⟩

#print axioms explicit_paper_room
#print axioms paper_room

end Andreev.Routing
