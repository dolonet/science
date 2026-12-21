import WordBag

namespace Andreev.Direct

theorem pair_values (n : ℕ) (desc : Bool) (x y : ℕ → ℕ)
    (left : SameBag n y (earlier desc n x))
    (right : SameBag n (back n y) (later desc n x)) : SameBag (2*n) y x := by
  intro f
  have split (z : ℕ → ℕ) :
      (∑ i ∈ Finset.range (2*n), f (z i)) =
        (∑ i ∈ Finset.range n, f (z i)) + ∑ i ∈ Finset.range n, f (back n z i) := by
    rw [two_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun j => f (z j)) (Nat.add_comm n i)
  rw [split y, split x, left f, right f, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases desc <;> rcases le_total (x i) (x (i+n)) with h | h <;>
    simp [earlier, later, lows, highs, back, min_eq_left, min_eq_right,
      max_eq_left, max_eq_right, h] <;> exact Nat.add_comm _ _

#print axioms Andreev.Direct.pair_values

end Andreev.Direct
