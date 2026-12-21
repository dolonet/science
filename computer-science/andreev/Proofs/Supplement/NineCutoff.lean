import Cutoff

namespace Andreev.Trace.Nine

open DG285.Plane

theorem cutoff : johnson (3^9) = 18 := by
  obtain ⟨cert,largest⟩ := maximal (q := 3^9) (by decide)
  apply le_antisymm
  · by_contra! h
    let d := johnson (3^9)
    have hd : 19 ≤ d := h
    have low : 3^9 ≤ 14 * (4*d^2) :=
      (show 3^9 ≤ 14 * (4 * 19^2) by decide).trans
        (Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 2)))
    apply (not_lt_of_ge (b := (2 : ℕ)^(3^9)) _) cert
    exact (Nat.pow_le_pow_right (by decide) low).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide : 2^14 ≤ 3^9) _)
  · apply largest
    exact (Nat.pow_le_pow_left (by decide : 3^9 ≤ 2^15) (4*18^2)).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide))

#print axioms Andreev.Trace.Nine.cutoff

end Andreev.Trace.Nine
