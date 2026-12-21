import BatcherLayers

namespace Andreev.Direct

theorem direction_child {h j : ℕ} (hj : j < h) (b : ℕ) :
    direction h j (2*b) = direction h (j+1) b ∧
      direction h j (2*b+1) = direction h (j+1) b := by
  have hsub : h - j = (h - (j+1)).succ := by omega
  have heven : (2*b) / 2 = b := by omega
  have hodd : (2*b+1) / 2 = b := by omega
  simp only [direction, hsub, Nat.testBit_succ, heven, hodd, and_self]

theorem direction_root (j b : ℕ) :
    direction j j (2*b) = false ∧ direction j j (2*b+1) = true := by
  have heven : (2*b) % 2 = 0 := by omega
  have hodd : (2*b+1) % 2 = 1 := by omega
  simp [direction, heven, hodd]

theorem direction_index {h j : ℕ} (hj : j ≤ h) (i : ℕ) :
    direction h j (i / 2^j) = i.testBit h := by
  unfold direction
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  congr 1
  omega

end Andreev.Direct

#print axioms Andreev.Direct.direction_child
#print axioms Andreev.Direct.direction_root
#print axioms Andreev.Direct.direction_index
