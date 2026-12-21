import PowerRecovery

namespace Andreev.Signs

theorem sign_unit {E : Type} [Field E] (w z t : E) (hw : w ≠ 0)
    (two : (2 : E) ≠ 0) (sq : t ^ 2 = z ^ 2 - 4 * w ^ 2) :
    ∃ u : Eˣ, (u : E) = (z + t) / (2 * w) ∧ ↑(u⁻¹ : Eˣ) = (z - t) / (2 * w) ∧
      z = w * ((u : E) + ↑(u⁻¹ : Eˣ)) := by
  have denominator_ne : 2 * w ≠ 0 := mul_ne_zero two hw
  have product_eq : (z + t) / (2 * w) * ((z - t) / (2 * w)) = 1 := by
    field_simp [denominator_ne]
    calc
      (z + t) * (z - t) = z ^ 2 - t ^ 2 := by ring
      _ = 2 * w * (2 * w) := by rw [sq]; ring
  have first_ne : (z + t) / (2 * w) ≠ 0 := by
    intro first_zero
    rw [first_zero, zero_mul] at product_eq
    exact zero_ne_one product_eq
  let u := Units.mk0 ((z + t) / (2 * w)) first_ne
  have unit_value : (u : E) = (z + t) / (2 * w) := rfl
  have inverse_value : ↑(u⁻¹ : Eˣ) = (z - t) / (2 * w) := by
    apply mul_left_cancel₀ first_ne
    rw [product_eq, ← unit_value, ← Units.val_mul]
    simp
  refine ⟨u, unit_value, inverse_value, ?_⟩
  rw [unit_value, inverse_value, ← add_div]
  field_simp [denominator_ne]
  ring

#print axioms Andreev.Signs.sign_unit

end Andreev.Signs
