import SampleRows

namespace Andreev.SampleField

open Polynomial

def sampleNu : F := 3 - (3 : F)⁻¹

/-- The discriminant divided by its value at the anchor for this path. -/
noncomputable def sampleDelta (S : Polynomial F) : Polynomial F :=
  C (sampleNu ^ 2)⁻¹ * (S ^ 2 - 4 * H ^ 2)

theorem H_eval_eleven : H.eval 11 = 8 := by
  rw [eval_H]
  decide

theorem Z_add_two_H_eval_eleven : (Z + 2 * H).eval 11 = 0 := by
  simp only [Z, eval_H, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  decide

theorem Z_add_two_H_derivative_eval_eleven : (Z + 2 * H).derivative.eval 11 = 6 := by
  simp only [Z, H, derivative_add, derivative_sub, derivative_mul, derivative_C,
    derivative_X, derivative_X_pow, derivative_ofNat, derivative_one, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, eval_natCast, eval_zero, eval_one]
  decide

private theorem sampleDelta_factor :
    sampleDelta Z = C (sampleNu ^ 2)⁻¹ * ((Z + 2 * H) * (Z - 2 * H)) := by
  unfold sampleDelta
  ring

theorem sampleDelta_Z_eval_eleven : (sampleDelta Z).eval 11 = 0 := by
  rw [sampleDelta_factor, eval_mul, eval_mul, Z_add_two_H_eval_eleven, zero_mul, mul_zero]

theorem sampleDelta_Z_derivative_eval_eleven : (sampleDelta Z).derivative.eval 11 = 4 := by
  have hZ : Z.eval 11 = -(2 * H.eval 11) := by
    have h := Z_add_two_H_eval_eleven
    simp only [eval_add, eval_mul, eval_ofNat] at h
    exact eq_neg_of_add_eq_zero_left h
  have hMinus : (Z - 2 * H).eval 11 = -1 := by
    simp only [eval_sub, eval_mul, eval_ofNat, hZ, H_eval_eleven]
    decide
  rw [sampleDelta_factor, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_mul, eval_C, derivative_mul, eval_add, eval_mul, eval_mul,
    Z_add_two_H_derivative_eval_eleven, hMinus, Z_add_two_H_eval_eleven,
    zero_mul, add_zero]
  decide

theorem sampleDelta_Z_simple_root :
    (sampleDelta Z).eval 11 = 0 ∧ (sampleDelta Z).derivative.eval 11 ≠ 0 := by
  exact ⟨sampleDelta_Z_eval_eleven, by rw [sampleDelta_Z_derivative_eval_eleven]; decide⟩

theorem sampleDelta_Z_not_square : ¬ ∃ U : Polynomial F, sampleDelta Z = U ^ 2 := by
  rintro ⟨U, hU⟩
  have hRoot := sampleDelta_Z_eval_eleven
  rw [hU, eval_pow, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hRoot
  apply sampleDelta_Z_simple_root.2
  simp only [hU, derivative_sq, eval_mul, hRoot, mul_zero, zero_mul]

theorem sampleDelta_twenty_four_H : sampleDelta (24 * H) = H ^ 2 := by
  change C (sampleNu ^ 2)⁻¹ * ((C 24 * H) ^ 2 - C 4 * H ^ 2) = H ^ 2
  rw [mul_pow, ← C_pow, ← sub_mul, ← C_sub, ← mul_assoc, ← C_mul]
  rw [show (sampleNu ^ 2)⁻¹ * ((24 : F) ^ 2 - 4) = 1 by decide, C_1, one_mul]

theorem recover_plus_twenty_four_H :
    C (2 : F)⁻¹ * (24 * H + C sampleNu * H) = 3 * H := by
  change C (2 : F)⁻¹ * (C 24 * H + C sampleNu * H) = C 3 * H
  rw [← add_mul, ← C_add, ← mul_assoc, ← C_mul]
  rw [show (2 : F)⁻¹ * (24 + sampleNu) = 3 by decide]

#print axioms Andreev.SampleField.H_eval_eleven
#print axioms Andreev.SampleField.Z_add_two_H_eval_eleven
#print axioms Andreev.SampleField.Z_add_two_H_derivative_eval_eleven
#print axioms Andreev.SampleField.sampleDelta_Z_eval_eleven
#print axioms Andreev.SampleField.sampleDelta_Z_derivative_eval_eleven
#print axioms Andreev.SampleField.sampleDelta_Z_simple_root
#print axioms Andreev.SampleField.sampleDelta_Z_not_square
#print axioms Andreev.SampleField.sampleDelta_twenty_four_H
#print axioms Andreev.SampleField.recover_plus_twenty_four_H

end Andreev.SampleField
