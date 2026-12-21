import PortNetwork

namespace Andreev.Bit

/-- Order the return on entry to the interval for position i. -/
def returnKey (d h i : ℕ) : ℕ :=
  (2 ^ (d - h) * i) * (2 * d + 2) + (d + 1 + h)

/-- Order the source on exit from the interval for position i. -/
def sourceKey (d h i : ℕ) : ℕ :=
  (2 ^ (d - h) * (i + 1)) * (2 * d + 2) + (d - h)

private theorem key_lt_of_boundary_lt {stride a b x y : ℕ}
    (hab : a < b) (hx : x < stride) :
    a * stride + x < b * stride + y := by
  have hm := Nat.mul_le_mul_right stride (show a + 1 ≤ b by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem returnKey_lt_sourceKey (d h i : ℕ) (hh : h ≤ d) :
    returnKey d h i < sourceKey d h i := by
  apply key_lt_of_boundary_lt
  · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (by positivity)
  · omega

theorem sourceKey_lt_returnKey_of_lt (d h i j : ℕ) (hij : i < j) :
    sourceKey d h i < returnKey d h j := by
  unfold sourceKey returnKey
  have hm := Nat.mul_le_mul_right (2 * d + 2)
    (Nat.mul_le_mul_left (2 ^ (d - h)) (show i + 1 ≤ j by omega))
  omega

theorem returnKey_lt_of_same_left (d h k i j : ℕ) (hh : h < k)
    (he : 2 ^ (d - h) * i = 2 ^ (d - k) * j) :
    returnKey d h i < returnKey d k j := by
  unfold returnKey
  rw [he]
  omega

theorem sourceKey_lt_of_same_right (d h k i j : ℕ) (hh : k < h) (hd : h ≤ d)
    (he : 2 ^ (d - h) * (i + 1) = 2 ^ (d - k) * (j + 1)) :
    sourceKey d h i < sourceKey d k j := by
  unfold sourceKey
  rw [he]
  omega

theorem sourceKey_lt_returnKey_of_same_boundary (d h k i j : ℕ)
    (he : 2 ^ (d - h) * (i + 1) = 2 ^ (d - k) * j) :
    sourceKey d h i < returnKey d k j := by
  unfold sourceKey returnKey
  rw [he]
  omega

private theorem adjacent_scale {d h : ℕ} (hh : h + 1 ≤ d) :
    2 ^ (d - h) = 2 ^ (d - (h + 1)) * 2 := by
  have he : d - h = d - (h + 1) + 1 := by omega
  rw [he, pow_succ]

theorem returnKey_parent_lt (d h i : ℕ) (hh : h + 1 ≤ d) :
    returnKey d h (i / 2) < returnKey d (h + 1) i := by
  unfold returnKey
  have hm := Nat.mul_le_mul_right (2 * d + 2)
    (Nat.mul_le_mul_left (2 ^ (d - (h + 1))) (show 2 * (i / 2) ≤ i by omega))
  simp only [adjacent_scale hh, Nat.mul_assoc] at hm ⊢
  omega

theorem sourceKey_lt_parent (d h i : ℕ) (hh : h + 1 ≤ d) :
    sourceKey d (h + 1) i < sourceKey d h (i / 2) := by
  unfold sourceKey
  have hm := Nat.mul_le_mul_right (2 * d + 2)
    (Nat.mul_le_mul_left (2 ^ (d - (h + 1))) (show i + 1 ≤ 2 * (i / 2 + 1) by omega))
  simp only [adjacent_scale hh, Nat.mul_assoc] at hm ⊢
  omega

private theorem scale_mul_portWidth {d h : ℕ} (hh : h ≤ d) :
    2 ^ (d - h) * portWidth h = portWidth d := by
  unfold portWidth
  calc
    2 ^ (d - h) * (4 * 2 ^ h) = 4 * (2 ^ (d - h) * 2 ^ h) := by ac_rfl
    _ = 4 * 2 ^ (d - h + h) := by rw [pow_add]
    _ = 4 * 2 ^ d := by rw [Nat.sub_add_cancel hh]

theorem returnKey_le_bound (d h i : ℕ) (hh : h ≤ d) (hi : i < portWidth h) :
    returnKey d h i ≤ (portWidth d + 1) * (2 * d + 2) := by
  have hb : 2 ^ (d - h) * i < portWidth d := by
    rw [← scale_mul_portWidth hh]
    exact Nat.mul_lt_mul_of_pos_left hi (by positivity)
  apply Nat.le_of_lt
  simpa only [returnKey, Nat.add_zero] using
    (key_lt_of_boundary_lt (y := 0) (Nat.lt_succ_of_lt hb) (by omega : d + 1 + h < 2 * d + 2))

theorem sourceKey_le_bound (d h i : ℕ) (hh : h ≤ d) (hi : i < portWidth h) :
    sourceKey d h i ≤ (portWidth d + 1) * (2 * d + 2) := by
  have hb : 2 ^ (d - h) * (i + 1) ≤ portWidth d := by
    rw [← scale_mul_portWidth hh]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
  apply Nat.le_of_lt
  simpa only [sourceKey, Nat.add_zero] using
    (key_lt_of_boundary_lt (y := 0) (Nat.lt_succ_of_le hb) (by omega : d - h < 2 * d + 2))

#print axioms returnKey_lt_sourceKey
#print axioms sourceKey_lt_returnKey_of_lt
#print axioms returnKey_lt_of_same_left
#print axioms sourceKey_lt_of_same_right
#print axioms sourceKey_lt_returnKey_of_same_boundary
#print axioms returnKey_parent_lt
#print axioms sourceKey_lt_parent
#print axioms returnKey_le_bound
#print axioms sourceKey_le_bound

end Andreev.Bit
