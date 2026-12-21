import WordBag

namespace Andreev.Direct

private theorem not_lt_of_sameBag {n : ℕ} {x y : ℕ → ℕ}
    (same : SameBag n x y) (hx : InOrder n false x) (hy : InOrder n false y)
    {i : ℕ} (hi : i < n) : ¬ x i < y i := by
  intro hlt
  let f (z : ℕ) : ℕ := if z ≤ x i then 1 else 0
  have pointwise (j : ℕ) (hj : j ∈ Finset.range n) : f (y j) ≤ f (x j) := by
    rcases le_total j i with hji | hij
    · have h : x j ≤ x i := hx j i hji hi
      by_cases hyj : y j ≤ x i <;> simp [f, h, hyj]
    · have h : y i ≤ y j := hy i j hij (Finset.mem_range.mp hj)
      simp [f, not_le_of_gt (hlt.trans_le h)]
  have strict : f (y i) < f (x i) := by
    simp [f, not_le_of_gt hlt]
  have sums := Finset.sum_lt_sum pointwise ⟨i, Finset.mem_range.mpr hi, strict⟩
  exact (ne_of_lt sums) (same f).symm

theorem sorted_unique {n : ℕ} {x y : ℕ → ℕ} (same : SameBag n x y)
    (hx : InOrder n false x) (hy : InOrder n false y) : ∀ i, i < n → x i = y i := by
  intro i hi
  exact le_antisymm (le_of_not_gt (not_lt_of_sameBag same.symm hy hx hi))
    (le_of_not_gt (not_lt_of_sameBag same hx hy hi))

#print axioms Andreev.Direct.sorted_unique

end Andreev.Direct
