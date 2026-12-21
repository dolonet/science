import OddWeights

namespace Andreev.OddPack

def joined (n : ℕ) (x y : Fin (2^n)) (u : Bool) : ℕ :=
  x.val + 2^n * y.val + 2^(2*n) * u.toNat

private theorem radix_lt {r x y bound : ℕ} (hx : x < r) (hy : y < bound) :
    x + r * y < r * bound := by
  calc
    x + r * y < r + r * y := Nat.add_lt_add_right hx _
    _ = r * (y + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ r * bound := Nat.mul_le_mul_left r hy

private theorem radix_inj {r x y a b : ℕ} (hx : x < r) (ha : a < r)
    (h : x + r * y = a + r * b) : x = a ∧ y = b := by
  have hm := congrArg (fun z : ℕ => z % r) h
  have hd := congrArg (fun z : ℕ => z / r) h
  refine ⟨?_, ?_⟩
  · simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha] using hm
  · simpa only [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx),
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt ha, Nat.zero_add] using hd

private theorem joined_radix (n : ℕ) (x y : Fin (2^n)) (u : Bool) :
    joined n x y u = x.val + 2^n * (y.val + 2^n * u.toNat) := by
  rw [joined, two_mul n, pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem joined_lt {n : ℕ} (x y : Fin (2^n)) (u : Bool) :
    joined n x y u < 2^(2*n+1) := by
  have hu : u.toNat < 2 := by cases u <;> decide
  rw [joined_radix, two_mul n, pow_add, pow_add, Nat.mul_assoc]
  exact radix_lt x.isLt (radix_lt y.isLt hu)

theorem joined_inj {n : ℕ} {x y a b : Fin (2^n)} {u v : Bool}
    (h : joined n x y u = joined n a b v) : x = a ∧ y = b ∧ u = v := by
  simp only [joined_radix] at h
  obtain ⟨hx, hrest⟩ := radix_inj x.isLt a.isLt h
  obtain ⟨hy, hu⟩ := radix_inj y.isLt b.isLt hrest
  exact ⟨Fin.ext hx, Fin.ext hy, by cases u <;> cases v <;> simp_all⟩

end Andreev.OddPack

#print axioms Andreev.OddPack.joined_lt
#print axioms Andreev.OddPack.joined_inj
