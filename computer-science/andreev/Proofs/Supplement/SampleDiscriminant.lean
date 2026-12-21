import SampleFieldData
import Mathlib.Tactic.ComputeDegree

namespace Andreev.SampleField

open Polynomial

theorem second_degree_le : second.degree ≤ 9 := by
  unfold second W H G
  compute_degree!

theorem tilted_degree : tilted.degree = 9 := by
  unfold tilted second W H G correction
  compute_degree
  all_goals first
    | decide
    | rw [coeff_X_of_ne_one (by decide : (3 : ℕ) ≠ 1)]
      decide

theorem tilted_degree_le : tilted.degree ≤ 9 := tilted_degree.le

theorem eval_W_five : W.eval 5 = 1 := by
  simp only [W, eval_mul, eval_H, eval_G]
  decide

theorem eval_tilted_add_two_W_five : (tilted + 2 * W).eval 5 = 0 := by
  simp only [tilted, second, correction, W, eval_add, eval_sub, eval_mul, eval_pow,
    eval_C, eval_X, eval_ofNat, eval_H, eval_G]
  decide

theorem eval_derivative_tilted_add_two_W_five :
    (derivative (tilted + 2 * W)).eval 5 = -1 := by
  simp only [tilted, second, correction, W, derivative_add, derivative_sub, derivative_mul,
    derivative_C, derivative_X, derivative_X_pow, derivative_ofNat, derivative_one,
    derivative_neg, H, G, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X, eval_ofNat, eval_neg, eval_zero, eval_one]
  decide

noncomputable def tiltedDiscriminant : Polynomial F := tilted^2 - 4*W^2

private theorem tiltedDiscriminant_factor :
    tiltedDiscriminant = (tilted + 2 * W) * (tilted - 2 * W) := by
  unfold tiltedDiscriminant
  ring

theorem eval_tiltedDiscriminant_five : tiltedDiscriminant.eval 5 = 0 := by
  rw [tiltedDiscriminant_factor, eval_mul, eval_tilted_add_two_W_five, zero_mul]

theorem eval_derivative_tiltedDiscriminant_five :
    tiltedDiscriminant.derivative.eval 5 = 4 := by
  have ht : tilted.eval 5 = -2 := by
    have h := eval_tilted_add_two_W_five
    simp only [eval_add, eval_mul, eval_ofNat, eval_W_five, mul_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hm : (tilted - 2 * W).eval 5 = -4 := by
    simp only [eval_sub, eval_mul, eval_ofNat, eval_W_five, ht]
    decide
  rw [tiltedDiscriminant_factor, derivative_mul, eval_add, eval_mul, eval_mul,
    eval_derivative_tilted_add_two_W_five, eval_tilted_add_two_W_five, hm, zero_mul,
    add_zero]
  decide

theorem tiltedDiscriminant_not_square : ¬ ∃ P : Polynomial F, tiltedDiscriminant = P^2 := by
  rintro ⟨P, hP⟩
  have hroot := eval_tiltedDiscriminant_five
  rw [hP, eval_pow, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hroot
  have hderiv := eval_derivative_tiltedDiscriminant_five
  simp only [hP, derivative_sq, eval_mul, hroot, mul_zero, zero_mul] at hderiv
  exact (by decide : (0 : F) ≠ 4) hderiv

theorem no_tilted_pair (A B : Polynomial F) (hs : A + B = tilted) (hp : A * B = W^2) :
    False := by
  apply tiltedDiscriminant_not_square
  refine ⟨A - B, ?_⟩
  rw [tiltedDiscriminant, ← hs, ← hp]
  ring

#print axioms Andreev.SampleField.second_degree_le
#print axioms Andreev.SampleField.tilted_degree
#print axioms Andreev.SampleField.tilted_degree_le
#print axioms Andreev.SampleField.eval_W_five
#print axioms Andreev.SampleField.eval_tilted_add_two_W_five
#print axioms Andreev.SampleField.eval_derivative_tilted_add_two_W_five
#print axioms Andreev.SampleField.eval_tiltedDiscriminant_five
#print axioms Andreev.SampleField.eval_derivative_tiltedDiscriminant_five
#print axioms Andreev.SampleField.tiltedDiscriminant_not_square
#print axioms Andreev.SampleField.no_tilted_pair

end Andreev.SampleField
