import BatcherLayers

namespace Andreev.Direct

private theorem block_address (h j b t : ℕ) (x : ℕ → ℕ)
    (ht : t < 2^(j+1)) :
    chunk (j+1) b (compareLayer h j x) t =
      if t < 2^j then earlier (direction h (j+1) b) (2^j) (chunk (j+1) b x) t
      else later (direction h (j+1) b) (2^j) (chunk (j+1) b x) (t-2^j) := by
  have hp : 0 < 2^(j+1) := pow_pos (by decide) _
  change compareLayer h j x (2^(j+1)*b + t) = _
  unfold compareLayer
  simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt ht, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem compare_left (h j b : ℕ) (x : ℕ → ℕ) (i : ℕ) (hi : i < 2^j) :
    chunk (j+1) b (compareLayer h j x) i =
      earlier (direction h (j+1) b) (2^j) (chunk (j+1) b x) i := by
  have ht : i < 2^(j+1) := by rw [pow_succ]; omega
  rw [block_address h j b i x ht, if_pos hi]

theorem compare_right (h j b : ℕ) (x : ℕ → ℕ) (i : ℕ) (hi : i < 2^j) :
    back (2^j) (chunk (j+1) b (compareLayer h j x)) i =
      later (direction h (j+1) b) (2^j) (chunk (j+1) b x) i := by
  have ht : i + 2^j < 2^(j+1) := by rw [pow_succ]; omega
  have hright : ¬ i + 2^j < 2^j := by omega
  rw [back, block_address h j b (i + 2^j) x ht, if_neg hright, Nat.add_sub_cancel]

#print axioms Andreev.Direct.compare_left
#print axioms Andreev.Direct.compare_right

end Andreev.Direct
