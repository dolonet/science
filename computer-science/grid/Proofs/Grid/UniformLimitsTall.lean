import Grid.UniformLimitsTallRates
import Grid.EstimatesSampleLimits

/-! Corollary 14 for a sequence whose longest side is at least three. Unit
axes have been omitted, and the dimensions may vary arbitrarily. -/
namespace Grid.Estimates

structure TallRectangles where
  dim : ℕ → ℕ
  size : (j : ℕ) → Fin (dim j) → ℤ
  axis : (j : ℕ) → Fin (dim j)
  sides : ∀ j i, 2 ≤ size j i
  longest : ∀ j i, size j i ≤ size j (axis j)
  long : ∀ j, 3 ≤ (size j (axis j)).toNat
  growth : Grows (fun j => area (size j) (axis j))

namespace TallRectangles

variable (R : TallRectangles)

def width (j : ℕ) := area (R.size j) (R.axis j)
def S (j : ℕ) := faceSum (area (R.size j)) (1/3)
def B (j : ℕ) := faceSum (area (R.size j)) beta
noncomputable def valid (j : ℕ) := (counts (R.size j)).g-gx (R.size j)
noncomputable def movable (j : ℕ) := (counts (R.size j)).r-gx (R.size j)-mu (volume (R.size j))
noncomputable def multiple (j : ℕ) := (counts (R.size j)).r-1+mu (volume (R.size j))

theorem positive (j : ℕ) (i : Fin (R.dim j)) : 1 ≤ R.size j i :=
  (by decide : (1:ℤ) ≤ 2).trans (R.sides j i)

theorem volume_gt_one (j : ℕ) : 1 < volume (R.size j) := by
  rw [← area_volume (R.size j) (R.axis j)]
  have hw : 0 < R.width j := area_pos (mem_screen.mpr fun i => ⟨R.positive j i,le_rfl⟩) _
  exact lt_of_lt_of_le (by decide : 1 < 3)
    (Nat.le_mul_of_pos_right (R.size j (R.axis j)).toNat hw |>.trans' (R.long j))

theorem S_pos (j : ℕ) : 0 < R.S j :=
  (pow_pos (by norm_num : (0:ℚ) < 1/3) (R.width j)).trans_le
    (face_sum_at_axis (R.axis j) (by norm_num))

theorem B_pos (j : ℕ) : 0 < R.B j :=
  (pow_pos betaPos (R.width j)).trans_le (face_sum_at_axis (R.axis j) betaPos.le)

theorem numerator_equivalent : Equivalent R.valid R.S :=
  equivalent_of_span_rate R.growth (by norm_num [tallCountK]) R.S_pos
    (fun j => tall_numerator_relative (R.sides j) (R.axis j) (R.longest j) (R.long j))

theorem movable_equivalent : Equivalent R.movable (fun j => 2*R.B j) :=
  equivalent_of_span_rate R.growth tallMovableK_pos
    (fun j => mul_pos (by norm_num) (R.B_pos j))
    (fun j => tall_movable_relative (R.sides j) (R.axis j) (R.longest j) (R.long j))

theorem multiple_equivalent : Equivalent R.multiple R.S :=
  equivalent_of_span_rate R.growth tallCountK_pos R.S_pos
    (fun j => tall_count_relative (R.sides j) (R.axis j) (R.longest j) (R.long j))

theorem multiple_subleading :
    Converges (fun j => (R.multiple j-2*rho (volume (R.size j))-R.S j)/R.S j) 0 := by
  apply span_rate_limit R.growth (K:=tallCountK+2) (by norm_num [tallCountK])
  intro j
  rw [sub_zero,abs_div,abs_of_pos (R.S_pos j),div_le_iff (R.S_pos j)]
  let Q := spanRate^(R.width j/4)
  have hp : rho (volume (R.size j)) ≤ Q * R.S j :=
    (white_mass_small (R.axis j) (R.long j)).trans
      (mul_le_mul_of_nonneg_left (face_sum_at_axis (R.axis j) (by norm_num))
        (pow_nonneg spanRate_pos.le _))
  have hz : 0 ≤ rho (volume (R.size j)) := pow_nonneg betaPos.le _
  have ⟨h₁,h₂⟩ : -(tallCountK*Q*R.S j) ≤ R.multiple j-R.S j ∧
      R.multiple j-R.S j ≤ tallCountK*Q*R.S j :=
    abs_le.mp (tall_count_relative (R.sides j) (R.axis j) (R.longest j) (R.long j))
  change |R.multiple j-2*rho (volume (R.size j))-R.S j| ≤ (tallCountK+2)*Q*R.S j
  rw [abs_le]
  have hQ : 0 ≤ Q*R.S j := mul_nonneg (pow_nonneg spanRate_pos.le _) (R.S_pos j).le
  exact ⟨by linarith only [h₁,hp], by linarith only [h₂,hz,hQ]⟩

theorem dictionary_movable :
    Equivalent (fun j => movableFraction (R.size j)) (fun j => R.S j/(2*R.B j)) := by
  have he : (fun j => movableFraction (R.size j)) = fun j => R.valid j/R.movable j := by
    funext j
    exact (sample_ratios (R.positive j) (R.volume_gt_one j)).2.2
  rw [he]
  exact quotient_equivalent R.numerator_equivalent R.movable_equivalent

theorem dictionary_multiple :
    Converges (fun j => multipleFraction (R.size j)) 1 := by
  have he : (fun j => multipleFraction (R.size j)) = fun j => R.valid j/R.multiple j := by
    funext j
    exact normalized_multiple (R.positive j) (R.volume_gt_one j)
  rw [he]
  exact quotient_same R.numerator_equivalent R.multiple_equivalent

end TallRectangles
end Grid.Estimates
