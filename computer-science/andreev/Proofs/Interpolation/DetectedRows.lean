import SignRatio
import SignLift
import SignZero

namespace Andreev.Signs

open Andreev.Network Andreev.Digits Andreev.PowerTest Polynomial Finset

/-- The selected rows force dense passage even with no normalization on W
and no restriction on the anchor unit. -/
theorem detected_rows {K E : Type} [Field K] [Field E] [Fintype K] (ι : K →+* E)
    (two : (2 : E) ≠ 0) {U : Finset K} {D : ℕ}
    (test : Detects U (2*D)) (size : 2*D < U.card) (room : 3*D ≤ Fintype.card K) :
    TestRows ι D U := by
  classical
  intro W hw g e Z pass
  by_cases zero : W = 0
  · subst W
    exact ⟨univ, by rw [card_univ]; omega, sign_zero ι g e U D Z (by omega) pass⟩
  let R := univ.filter fun x => W.eval x ≠ 0
  have dense : 2 * Fintype.card K ≤ 3 * R.card := by
    have le := DG285.SignedRecovery.count_after_removing_roots W zero univ
    rw [card_univ] at le
    dsimp only [R]
    omega
  refine ⟨R, dense, pass.1, pass.2.1, ?_⟩
  intro x hx
  let H := Z^2 - C 4 * W^2
  have deg : H.natDegree ≤ 2*D := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow]
      exact Nat.mul_le_mul_left _ pass.1
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, natDegree_pow]
      simpa only [mul_comm] using Nat.mul_le_mul_left 2 hw
  obtain ⟨y,hy,r,ratio⟩ := sign_ratio test size H deg x
  obtain ⟨v, action, source⟩ := pass.2.2 y hy
  exact sign_lift ι two g v action _ _ _ _ r (mem_filter.mp hx).2 source
    (by simpa only [H, eval_sub, eval_pow, eval_mul, eval_C] using ratio)

#print axioms detected_rows

end Andreev.Signs
