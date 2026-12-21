import PairIndex
import LayerRead

namespace Andreev.Direct

theorem pair_outputs (h j i : ℕ) (x : ℕ → ℕ) :
    let u := minIndex h j i
    let v := maxIndex h j i
    compareLayer h j x u = min (x u) (x v) ∧
      compareLayer h j x v = max (x u) (x v) := by
  let b := i / 2^(j+1)
  let t := i % 2^j
  have ht : t < 2^j := Nat.mod_lt _ (pow_pos (by decide) _)
  have left := compare_left h j b x t ht
  have right := compare_right h j b x t ht
  cases hd : direction h (j+1) b
  · have hs : descending h j i = false := hd
    simp only [minIndex, maxIndex, hs, Bool.false_eq_true, if_false]
    constructor
    · simpa [earlier, hd, chunk, lows, firstIndex, secondIndex, b, t, Nat.add_assoc] using left
    · simpa [later, hd, back, chunk, highs, firstIndex, secondIndex, b, t, Nat.add_assoc] using right
  · have hs : descending h j i = true := hd
    simp only [minIndex, maxIndex, hs, if_true]
    constructor
    · rw [min_comm]
      simpa [later, hd, back, chunk, lows, firstIndex, secondIndex, b, t, Nat.add_assoc] using right
    · rw [max_comm]
      simpa [earlier, hd, chunk, highs, firstIndex, secondIndex, b, t, Nat.add_assoc] using left

#print axioms Andreev.Direct.pair_outputs

end Andreev.Direct
