import SampleEleven
import Mathlib.Tactic.ComputeDegree

namespace Andreev.SampleField

open Polynomial

private theorem sample_Z_degree : Z.degree = 6 := by
  unfold Z
  compute_degree <;> decide

private theorem sample_H_degree : H.degree = 3 := by
  unfold H
  compute_degree <;> decide

/-- The passing degree-six example has a discriminant of degree twelve. -/
theorem sample_discriminant_degree : (Z ^ 2 - 4 * H ^ 2).degree = 12 := by
  have high : (Z ^ 2).degree = 12 := by
    rw [degree_pow, sample_Z_degree]
    rfl
  have low : (4 * H ^ 2).degree = 6 := by
    rw [show (4 : Polynomial F) = C (4 : F) from (C_eq_natCast 4).symm]
    rw [degree_C_mul (by decide), degree_pow, sample_H_degree]
    rfl
  rw [degree_sub_eq_left_of_degree_lt (by rw [low, high]; decide), high]

/-- Dividing by the nonzero anchor value preserves the degree. -/
theorem sample_normalized_discriminant_degree : (sampleDelta Z).degree = 12 := by
  rw [sampleDelta, degree_C_mul (by decide), sample_discriminant_degree]

/-- The example is outside the degree range of the scalar power test. -/
theorem sample_discriminant_beyond_test : Real.sqrt (31 : ℝ) / 100 < 12 := by
  have hs : (Real.sqrt (31 : ℝ)) ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  by_contra! h
  nlinarith

end Andreev.SampleField

#print axioms Andreev.SampleField.sample_discriminant_degree
#print axioms Andreev.SampleField.sample_normalized_discriminant_degree

#print axioms Andreev.SampleField.sample_discriminant_beyond_test
