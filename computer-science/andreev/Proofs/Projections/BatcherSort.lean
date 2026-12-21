import BatcherMerge

namespace Andreev.Direct

theorem group_correct (h b : ℕ) (x : ℕ → ℕ) :
    SameBag (2^h) (chunk h b (sortLayers h x)) (chunk h b x) ∧
      InOrder (2^h) (direction h h b) (chunk h b (sortLayers h x)) := by
  induction h generalizing b with
  | zero =>
    rw [pow_zero,sortLayers]
    exact ⟨fun _ => rfl,order_one _ _⟩
  | succ h ih =>
    have left := ih (2*b)
    have right := ih (2*b+1)
    obtain ⟨dl,dr⟩ := direction_root h b
    rw [chunk_left,chunk_left,dl] at left
    rw [chunk_right,chunk_right,dr] at right
    have hn : 0 < 2^h := by positivity
    have size : 2^(h+1) = 2*2^h := pow_succ' _ _
    have bit := bitonic_halves hn left.2 right.2
    have same := bag_halves left.1 right.1
    rw [← size] at bit same
    have merged := merge_correct (h+1) (h+1) le_rfl b _ bit
    rw [sortLayers]
    exact ⟨merged.1.trans same,merged.2⟩

theorem batcher_sort (d : ℕ) (x : ℕ → ℕ) :
    SameBag (2^d) (sortLayers d x) x ∧ InOrder (2^d) false (sortLayers d x) := by
  have zero (y : ℕ → ℕ) : chunk d 0 y = y := by funext i; simp [chunk]
  have up : direction d d 0 = false := (direction_root d 0).1
  simpa only [zero,up] using group_correct d 0 x

theorem sort_target {d : ℕ} (x y : ℕ → ℕ) (sorted : InOrder (2^d) false y) :
    (∀ i, i < 2^d → sortLayers d x i = y i) ↔ SameBag (2^d) x y := by
  obtain ⟨same,ordered⟩ := batcher_sort d x
  exact ⟨fun h => same.symm.trans (sameBag_of_agree h),
    fun h => sorted_unique (same.trans h) ordered sorted⟩

#print axioms group_correct
#print axioms batcher_sort
#print axioms sort_target

end Andreev.Direct
