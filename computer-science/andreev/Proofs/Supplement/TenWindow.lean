import TenLoss
import TenDemand

namespace Andreev.Nonprime

open Andreev.Bit

/-- The ceiling and floor of the example are taken before applying either test. -/
theorem ten_window {C : ℝ} (pos : 0 < C) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      let k := q-tenGap q
      2 ≤ tenSize q ∧ tenSize q+2 ≤ q ∧ q-k = tenGap q ∧ k < q ∧
      Real.sqrt q < (tenSize q:ℝ)^2 ∧ (tenGap q:ℝ) < tenScale q ^ 3 ∧
      (∀ h c, Margin C c q h k (tenScale q)) ∧
      ∀ p : ℕ, 2 ≤ p → q = p^3 → C * tenScale q ≤ fixedMargin p 3 k := by
  obtain ⟨N,loss⟩ := tenLoss
  obtain ⟨M,need⟩ := eventually_ten_demand (mul_pos (by norm_num : (0:ℝ) < 3) pos)
  refine ⟨max N M,?_⟩
  intro q hq k
  obtain ⟨hs,big,gap,sq,bad⟩ := loss q ((max_le_iff.mp hq).1)
  obtain ⟨demand,small⟩ := need q ((max_le_iff.mp hq).2)
  have four : 4 ≤ q := by omega
  have above : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have gp : 0 < tenGap q := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le above) _)
  have eq : q-k = tenGap q := by dsimp only [k]; omega
  have lo : k < q := by dsimp only [k]; omega
  have force : (q:ℝ)^(2/3:ℝ) ≤ (q:ℝ)-k := by
    rw [← Nat.cast_sub lo.le,eq]
    exact Nat.le_ceil _
  have smallk : root 3 q ≤ (k:ℝ) := by
    apply (third_le_sqrt (by omega)).trans
    apply (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩)
    have h : q ≤ 2*k := by dsimp only [k]; omega
    exact_mod_cast (show q ≤ k^2 by
      rw [pow_two]
      exact h.trans (Nat.mul_le_mul_right _ (by omega)))
  have lg : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) above
  have ls : 0 ≤ Real.logb 2 ((tenSize q:ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (tenSize q)])
  have sc : 0 ≤ tenScale q := by dsimp only [tenScale]; positivity
  have bound : C * tenScale q ≤ root 3 q := by linarith only [small,mul_nonneg pos.le sc]
  refine ⟨hs,big,eq,lo,sq,bad,fun h c => ⟨le_min (bound.trans smallk) bound,Or.inl ?_⟩,?_⟩
  · have H := demand.trans force
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg pos.le sc)).trans
      (by linarith only [H,mul_nonneg (mul_nonneg pos.le sc) (root_nonneg 3 q)])
  · intro p hp card
    have pow : root 3 q = (p:ℝ) := by rw [card,root_of_power p (by decide)]
    refine le_min (bound.trans smallk) (le_min ?_ ?_)
    · norm_num
      exact bound.trans_eq pow
    · have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      apply (le_div_iff (show (0:ℝ) < ((3*p:ℕ):ℝ) by rw [Nat.cast_mul]; exact mul_pos (by norm_num) hp')).mpr
      rw [← card,Nat.cast_mul,← pow]
      push_cast
      linarith only [demand.trans force]

#print axioms ten_window

end Andreev.Nonprime
