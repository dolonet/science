import FreshOrbit

namespace Andreev.Subfield

variable {K : Type} [Field K] {P r : ℕ}

def reversePower (P : ℕ) {r : ℕ} (i j : Fin r) : ℕ :=
  P ^ (r - 1) - P ^ i.val + (P ^ j.val - 1)

theorem reversePower_le (hp : 2 ≤ P) (i j : Fin r) :
    reversePower P i j ≤ 2 * (P ^ (r - 1) - 1) := by
  have hi := Nat.one_le_pow i.val P (by omega)
  have hj : P ^ j.val ≤ P ^ (r - 1) :=
    Nat.pow_le_pow_right (by omega) (by have := j.isLt; omega)
  unfold reversePower
  omega

theorem reversePower_zero (hp : 2 ≤ P) (i j : Fin r) :
    reversePower P i j = 0 ↔ i.val = r - 1 ∧ j.val = 0 := by
  have hi : P ^ i.val ≤ P ^ (r - 1) :=
    Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)
  have hj := Nat.one_le_pow j.val P (by omega)
  constructor
  · intro h
    unfold reversePower at h
    have hiEq : P ^ i.val = P ^ (r - 1) := by omega
    have hjEq : P ^ j.val = P ^ (0 : ℕ) := by rw [pow_zero]; omega
    exact ⟨Nat.pow_right_injective hp hiEq, Nat.pow_right_injective hp hjEq⟩
  · rintro ⟨hiEq, hjEq⟩
    simp [reversePower, hiEq, hjEq]

theorem reversePower_eval (hp : 2 ≤ P) {u : K} (hu : u ≠ 0) (i j : Fin r) :
    (u⁻¹) ^ reversePower P i j =
      (u⁻¹) ^ (P ^ (r - 1) - 1) * (u ^ (P ^ i.val) / u ^ (P ^ j.val)) := by
  have hi : P ^ i.val ≤ P ^ (r - 1) :=
    Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)
  have hj := Nat.one_le_pow j.val P (by omega)
  have htop := Nat.one_le_pow (r - 1) P (by omega)
  have hsum : reversePower P i j + P ^ i.val = P ^ (r - 1) - 1 + P ^ j.val := by
    unfold reversePower
    omega
  have hdiv : (u⁻¹) ^ (P ^ j.val) / (u⁻¹) ^ (P ^ i.val) =
      u ^ (P ^ i.val) / u ^ (P ^ j.val) := by
    rw [inv_pow, inv_pow, inv_div_inv]
  rw [← hdiv, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ (inv_ne_zero hu))]
  rw [← pow_add, ← pow_add, hsum]

end Andreev.Subfield

#print axioms Andreev.Subfield.reversePower_le
#print axioms Andreev.Subfield.reversePower_zero
#print axioms Andreev.Subfield.reversePower_eval
