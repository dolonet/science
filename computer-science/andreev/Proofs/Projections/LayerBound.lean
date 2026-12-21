import BatcherLayers

namespace Andreev.Direct

theorem compare_offset (j i : ℕ) :
    (if i % 2^(j+1) < 2^j then i % 2^(j+1) else i % 2^(j+1) - 2^j) =
      i % 2^j := by
  have reduced : i % 2^(j+1) % 2^j = i % 2^j :=
    Nat.mod_mod_of_dvd i ⟨2, pow_succ 2 j⟩
  split
  next h => exact (Nat.mod_eq_of_lt h).symm.trans reduced
  next h =>
    have within := Nat.mod_lt i (pow_pos (by decide : 0 < (2 : ℕ)) (j+1))
    rw [pow_succ] at within
    have low : i % 2^(j+1) - 2^j < 2^j := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt low] at reduced
    exact reduced

theorem compare_choice (h j : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    let b := i / 2^(j+1)
    let t := i % 2^j
    compareLayer h j x i = chunk (j+1) b x t ∨
      compareLayer h j x i = chunk (j+1) b x (t+2^j) := by
  dsimp only [compareLayer]
  have offset := compare_offset j i
  split
  next low =>
    rw [if_pos low] at offset
    rw [← offset]
    simp only [earlier]
    split
    · exact max_choice _ _
    · exact min_choice _ _
  next high =>
    rw [if_neg high] at offset
    rw [← offset]
    simp only [later]
    split
    · exact min_choice _ _
    · exact max_choice _ _

theorem compare_indices_lt {d j i : ℕ} (hj : j < d) (hi : i < 2^d) :
    let b := i / 2^(j+1)
    let t := i % 2^j
    2^(j+1)*b + t < 2^d ∧ 2^(j+1)*b + (t+2^j) < 2^d := by
  dsimp only
  have blockPos : 0 < (2 : ℕ)^(j+1) := pow_pos (by decide) _
  have factor : (2 : ℕ)^(j+1) * 2^(d-(j+1)) = 2^d := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hj)]
  have blockLt : i / 2^(j+1) < 2^(d-(j+1)) :=
    (Nat.div_lt_iff_lt_mul blockPos).2 (by rwa [mul_comm, factor])
  have endLe : 2^(j+1) * (i / 2^(j+1) + 1) ≤ 2^d := by
    rw [← factor]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt blockLt)
  have offsetLt : i % 2^j + 2^j < 2^(j+1) := by
    have rem := Nat.mod_lt i (pow_pos (by decide : 0 < (2 : ℕ)) j)
    rw [pow_succ]
    omega
  rw [Nat.mul_add, Nat.mul_one] at endLe
  omega

theorem compare_bound {d j : ℕ} (hj : j < d) (h : ℕ) {x : ℕ → ℕ} {m : ℕ}
    (bound : ∀ i, i < 2^d → x i ≤ m) :
    ∀ i, i < 2^d → compareLayer h j x i ≤ m := by
  intro i hi
  obtain ⟨left, right⟩ := compare_indices_lt hj hi
  rcases compare_choice h j x i with eq | eq
  · rw [eq]
    exact bound _ left
  · rw [eq]
    exact bound _ right

end Andreev.Direct

#print axioms Andreev.Direct.compare_offset
#print axioms Andreev.Direct.compare_choice
#print axioms Andreev.Direct.compare_indices_lt
#print axioms Andreev.Direct.compare_bound
