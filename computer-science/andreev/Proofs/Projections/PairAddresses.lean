import PairIndex

namespace Andreev.Direct

theorem pair_address_coordinates (j i : ℕ) :
    firstIndex j i / 2^(j+1) = i / 2^(j+1) ∧
    firstIndex j i % 2^j = i % 2^j ∧
    secondIndex j i / 2^(j+1) = i / 2^(j+1) ∧
    secondIndex j i % 2^j = i % 2^j := by
  have digitPos : 0 < (2 : ℕ)^j := pow_pos (by decide) _
  have blockPos : 0 < (2 : ℕ)^(j+1) := pow_pos (by decide) _
  have remLt := Nat.mod_lt i digitPos
  have secondLt : i % 2^j + 2^j < 2^(j+1) := by
    rw [pow_succ]
    omega
  have firstLt : i % 2^j < 2^(j+1) := by omega
  have firstRem : firstIndex j i % 2^j = i % 2^j := by
    unfold firstIndex
    rw [pow_succ, Nat.mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt remLt]
  refine ⟨?_, firstRem, ?_, ?_⟩
  · rw [firstIndex, Nat.mul_add_div blockPos, Nat.div_eq_of_lt firstLt, Nat.add_zero]
  · unfold secondIndex firstIndex
    rw [Nat.add_assoc, Nat.mul_add_div blockPos, Nat.div_eq_of_lt secondLt, Nat.add_zero]
  · unfold secondIndex
    rw [Nat.add_mod, firstRem, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt remLt]

private theorem index_in_pair (j i : ℕ) :
    i = firstIndex j i ∨ i = secondIndex j i := by
  have offset := compare_offset j i
  have decomp := Nat.div_add_mod i (2^(j+1))
  by_cases low : i % 2^(j+1) < 2^j
  · rw [if_pos low] at offset
    left
    unfold firstIndex
    omega
  · rw [if_neg low] at offset
    right
    unfold secondIndex firstIndex
    omega

theorem pair_addresses (h j i : ℕ) :
    let u := minIndex h j i
    let v := maxIndex h j i
    u ≠ v ∧ (i = u ∨ i = v) ∧ minIndex h j u = u ∧ maxIndex h j u = v ∧
      minIndex h j v = u ∧ maxIndex h j v = v := by
  obtain ⟨firstDiv, firstRem, secondDiv, secondRem⟩ := pair_address_coordinates j i
  have firstFirst : firstIndex j (firstIndex j i) = firstIndex j i := by
    rw [firstIndex, firstDiv, firstRem]
    rfl
  have firstSecond : firstIndex j (secondIndex j i) = firstIndex j i := by
    unfold firstIndex
    rw [secondDiv, secondRem]
  have secondFirst : secondIndex j (firstIndex j i) = secondIndex j i := by
    unfold secondIndex
    rw [firstFirst]
  have secondSecond : secondIndex j (secondIndex j i) = secondIndex j i := by
    rw [secondIndex, firstSecond]
    rfl
  have descFirst : descending h j (firstIndex j i) = descending h j i := by
    unfold descending
    rw [firstDiv]
  have descSecond : descending h j (secondIndex j i) = descending h j i := by
    unfold descending
    rw [secondDiv]
  have distinct : firstIndex j i ≠ secondIndex j i := by
    have digitPos : 0 < (2 : ℕ)^j := pow_pos (by decide) _
    unfold secondIndex
    omega
  dsimp only [minIndex, maxIndex]
  cases dir : descending h j i
  · simp only [dir, Bool.false_eq_true, if_false, firstFirst, firstSecond, secondFirst,
      secondSecond, descFirst, descSecond, and_true]
    exact ⟨distinct, index_in_pair j i⟩
  · simp only [dir, if_true, firstFirst, firstSecond, secondFirst, secondSecond,
      descFirst, descSecond, and_true]
    exact ⟨Ne.symm distinct, (index_in_pair j i).symm⟩

end Andreev.Direct

#print axioms Andreev.Direct.pair_address_coordinates
#print axioms Andreev.Direct.pair_addresses
