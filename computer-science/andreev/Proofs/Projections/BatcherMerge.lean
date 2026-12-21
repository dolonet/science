import BatcherLayers
import LayerRead
import DirectionBits

namespace Andreev.Direct

theorem order_one (x : ℕ → ℕ) (desc : Bool) : InOrder 1 desc x := by
  intro i j ij hj
  rw [show i = j by omega]
  simp

/-- After the j lower layers, each bitonic block of length 2^j has been
sorted in the direction determined by bit h of its absolute positions. -/
theorem merge_correct (h j : ℕ) (le : j ≤ h) (b : ℕ) (x : ℕ → ℕ)
    (input : Bitonic (2^j) (chunk j b x)) :
    SameBag (2^j) (chunk j b (mergeLayers h j x)) (chunk j b x) ∧
      InOrder (2^j) (direction h j b) (chunk j b (mergeLayers h j x)) := by
  induction j generalizing b x with
  | zero =>
    rw [pow_zero,mergeLayers]
    exact ⟨fun _ => rfl,order_one _ _⟩
  | succ j ih =>
    have size : 2^(j+1) = 2*2^j := pow_succ' _ _
    rw [size] at input
    rw [size,mergeLayers]
    have hn : 0 < 2^j := by positivity
    obtain ⟨l,r,_⟩ := bitonic_children hn input (direction h (j+1) b)
    have lc := compare_left h j b x
    have rc := compare_right h j b x
    have bl : Bitonic (2^j) (chunk j (2*b) (compareLayer h j x)) := by
      rw [chunk_left]
      exact bitonic_congr (fun i hi => (lc i hi).symm) l
    have br : Bitonic (2^j) (chunk j (2*b+1) (compareLayer h j x)) := by
      rw [chunk_right]
      exact bitonic_congr (fun i hi => (rc i hi).symm) r
    have left := ih (by omega) _ (compareLayer h j x) bl
    have right := ih (by omega) _ (compareLayer h j x) br
    obtain ⟨dl,dr⟩ := direction_child (show j < h from le) b
    rw [chunk_left,chunk_left,dl] at left
    rw [chunk_right,chunk_right,dr] at right
    exact merge_finish hn input (left.1.trans (sameBag_of_agree lc))
      (right.1.trans (sameBag_of_agree rc)) left.2 right.2

#print axioms order_one
#print axioms merge_correct

end Andreev.Direct
