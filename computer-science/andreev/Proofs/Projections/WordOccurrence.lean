import WordBag

namespace Andreev.Direct

theorem bag_hit {n : ℕ} {x y : ℕ → ℕ} (h : SameBag n x y) (i : ℕ) (hi : i < n) :
    ∃ j, j < n ∧ x i = y j := by
  by_contra hn
  let weight (t : ℕ) : ℕ := if t = x i then 1 else 0
  have hpos : 0 < ∑ j ∈ Finset.range n, weight (x j) := by
    apply Finset.sum_pos'
    · exact fun _ _ => Nat.zero_le _
    · exact ⟨i, Finset.mem_range.mpr hi, by simp [weight]⟩
  have hzero : (∑ j ∈ Finset.range n, weight (y j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne : y j ≠ x i := fun he => hn ⟨j, Finset.mem_range.mp hj, he.symm⟩
    simp [weight, hne]
  rw [h weight, hzero] at hpos
  exact (Nat.lt_irrefl 0) hpos

theorem bag_halves {n : ℕ} {x y : ℕ → ℕ} (h : SameBag n x y)
    (g : SameBag n (back n x) (back n y)) : SameBag (2 * n) x y := by
  intro f
  simp only [two_mul, Finset.sum_range_add]
  simpa only [back, Nat.add_comm n] using congrArg₂ (· + ·) (h f) (g f)

#print axioms Andreev.Direct.bag_hit
#print axioms Andreev.Direct.bag_halves

end Andreev.Direct
