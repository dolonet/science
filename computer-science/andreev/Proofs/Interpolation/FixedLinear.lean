import WideLinear

namespace Andreev.Bit

theorem fixed_linear {p h m k : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h) (hm : 0 < m)
    (large : p^h / 3 < k) (lim : 1000*m ≤ p^((h-1)/2))
    (gap : 1000*m*(h*p) + k ≤ p^h) :
    2 < h ∧ 7*m ≤ p^((h-1)/2) ∧ (p-1)*(7*m) ≤ k+1 ∧
      h*((p-1)*(7*m)) + m + k ≤ p^h := by
  have height : 2 < h := by
    by_contra hn
    have he : h = 2 := by omega
    subst h
    norm_num at lim
    omega
  have count : 3 * (7*m) ≤ p^(h-1) :=
    (show 3 * (7*m) ≤ p^((h-1)/2) by omega).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have psub : p-1 ≤ p := Nat.sub_le p 1
  have weight : (p-1)*(7*m) ≤ p*(7*m) := Nat.mul_le_mul_right _ psub
  have degree : 3 * ((p-1)*(7*m)) ≤ p^h := calc
    _ ≤ 3 * (p*(7*m)) := Nat.mul_le_mul_left 3 weight
    _ = p * (3*(7*m)) := by ring
    _ ≤ p * p^(h-1) := Nat.mul_le_mul_left p count
    _ = p^h := by
      rw [← pow_succ', show h-1+1 = h by omega]
  have budget : m ≤ m*(h*p) :=
    (mul_one m).symm.le.trans (Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr (by positivity)))
  have rows : h*((p-1)*(7*m)) + m ≤ 1000*m*(h*p) := calc
    _ ≤ h*(p*(7*m)) + m := Nat.add_le_add_right (Nat.mul_le_mul_left h weight) _
    _ = 7*(m*(h*p)) + m := by ring
    _ ≤ 1000*(m*(h*p)) := by omega
    _ = _ := by ring
  exact ⟨height, by omega, by omega, (Nat.add_le_add_right rows k).trans gap⟩

#print axioms Andreev.Bit.fixed_linear

end Andreev.Bit
