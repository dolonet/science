import FixedRoom

namespace Andreev.Nonprime

/-- The factor `h * p` fits the fifth-root budget for heights at least five. -/
theorem fifth_bound {p h : ℕ} (hp : 2 ≤ p) (hh : 5 ≤ h) :
    (h * p)^5 ≤ 6^5 * p^h := by
  have largeBound (m : ℕ) (hm : 7 ≤ m) : m^5 ≤ 6^5 * 2^(m - 5) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ h large ih =>
      have step : 7 * (h + 1) ≤ 8 * h := by omega
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7^5)
      calc
        7^5 * (h + 1)^5 ≤ 8^5 * h^5 := by
          simpa only [mul_pow] using Nat.pow_le_pow_left step 5
        _ ≤ (7^5 * 2) * h^5 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (7^5 * 2) * (6^5 * 2^(h - 5)) := Nat.mul_le_mul_left _ ih
        _ = 7^5 * (6^5 * 2^(h + 1 - 5)) := by
          rw [show h + 1 - 5 = (h - 5) + 1 by omega, pow_succ 2 (h - 5)]
          ac_rfl
  have heightBound : h^5 ≤ 6^5 * 2^(h - 5) := by
    by_cases small : h ≤ 6
    · interval_cases h <;> decide
    exact largeBound h (by omega)
  calc
    (h * p)^5 = h^5 * p^5 := mul_pow h p 5
    _ ≤ (6^5 * 2^(h - 5)) * p^5 := Nat.mul_le_mul_right _ heightBound
    _ ≤ (6^5 * p^(h - 5)) * p^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    _ = 6^5 * p^h := by rw [mul_assoc, ← pow_add, show h - 5 + 5 = h by omega]

end Andreev.Nonprime

#print axioms Andreev.Nonprime.fifth_bound
