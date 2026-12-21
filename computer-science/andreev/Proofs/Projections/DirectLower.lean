import LargeOrderLog
import LeadingConstant
import FactorialAsymptotic
import SmallOrderLog
import SupportLog
import DirectSupport

namespace Andreev.Direct

open Andreev.Cost DG285.Plane Andreev.Projection DG29.NW

/-- The order bound is uniform in the indexing field and coefficient field. -/
theorem order_lower {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m q : ℕ, N ≤ m → 2 ≤ q → (m-1).factorial ≤ q^(johnson q+1) →
      (2-ε)*(m : ℝ)^2*Real.logb 2 m ≤ (q : ℝ) := by
  let δ := min (ε/10) (1/4)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have small : δ ≤ 1/4 := min_le_right _ _
  obtain ⟨A,fac⟩ := factorial_asymptotic hd small
  obtain ⟨B,loss⟩ := small_order_log hd
  obtain ⟨C,hC⟩ := exists_nat_ge ((2+δ)/δ)
  refine ⟨max 4 (max A (max B C)),fun m q hm hq count => ?_⟩
  have m4 : 4 ≤ m := by omega
  have m1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have q1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) m1
  have hh := Real.logb_pos (by norm_num : (1 : ℝ) < 2) q1
  rcases le_total (m^2 * (Real.logb 2 m)^2 : ℝ) (q : ℝ) with large | bound
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2-ε ≤ 2) (sq_nonneg _)) hl.le).trans
        (large_order_log m4 large)
  have scale : 2+δ ≤ δ*m := by
    have le : (C : ℝ) ≤ m := by exact_mod_cast (show C ≤ m by omega)
    rw [mul_comm]
    exact (div_le_iff hd).mp (hC.trans le)
  have coeff : 2-ε ≤ 2-10*δ := by
    have sub : δ ≤ ε/10 := min_le_left _ _
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff
    (sq_nonneg _)) hl.le).trans ?_
  exact leading_constant hd small (zero_lt_one.trans m1) (zero_lt_one.trans q1) hl hh
    scale (loss m q (by omega) hq bound)
    ((fac m (by omega)).trans (support_log (m := m) hq count))
    ((johnson_test hq).mp le_rfl)

theorem direct_lower {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 → ∀ (K F : Type) [Field K] [Fintype K] [Field F],
      IsProjection (nisanWigderson K F (johnson (Fintype.card K))) (HC F n) →
      (2-ε)*((n+2 : ℕ) : ℝ)^2*Real.logb 2 (n+2 : ℕ) ≤ (Fintype.card K : ℝ) := by
  obtain ⟨N,limit⟩ := order_lower he
  refine ⟨N,fun n hn K F _ _ _ proj => ?_⟩
  exact limit (n+2) _ hn Fintype.one_lt_card (direct_support proj)

#print axioms order_lower
#print axioms direct_lower

end Andreev.Direct
