import SampleImages

namespace Andreev.SampleField

open Polynomial

noncomputable def mix : Polynomial F := 24 * H - 1 + (X - 1)^30

private theorem eval_mix (t : F) :
    mix.eval t = 24 * H.eval t - 1 + (t - 1)^30 := by
  simp [mix]

theorem mix_eval_one : mix.eval 1 = 3 * (H.eval 1)^2 + (3 : F)⁻¹ := by
  rw [eval_mix, eval_H]
  decide

theorem mix_eval_of_ne_one (t : F) (ht : t ≠ 1) : mix.eval t = 24 * H.eval t := by
  rw [eval_mix, show (t - 1)^30 = 1 from
    ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr ht), sub_add_cancel]

theorem mix_separates : H.eval 1 = H.eval (-2) ∧ mix.eval 1 ≠ mix.eval (-2) := by
  simp only [eval_mix, eval_H]
  decide

theorem Z_eval_three : Z.eval 3 = 24 := by
  simp [Z]
  decide

theorem Z_eval_twelve : Z.eval 12 = 6 := by
  simp [Z]
  decide

theorem Z_separates : H.eval 3 = H.eval 12 ∧ Z.eval 3 ≠ Z.eval 12 := by
  rw [Z_eval_three, Z_eval_twelve]
  simp only [eval_H]
  decide

theorem Z_normalized_twenty_seven : Z.eval 27 / H.eval 27 = 25 ∧
    (25 : F) = 12 + 13 := by
  simp [Z, eval_H]
  decide

theorem H_edge_values : H.eval 3 = 1 ∧ H.eval 27 = 12 ∧
    (12 : F) = 3 * 16^3 := by
  simp only [eval_H]
  decide

theorem edge_anchor_pairs :
    (((3 : Polynomial F) * H).eval 3, (C (3 : F)⁻¹ * H).eval 3) = (3, 21) ∧
    (((3 : Polynomial F) * H^2).eval 3, (C (3 : F)⁻¹).eval 3) = (3, 21) ∧
    ((3 : Polynomial F).eval 3, (C (3 : F)⁻¹ * H^2).eval 3) = (3, 21) := by
  simp [H_edge_values.1]
  decide

theorem edge_pair_zero :
    (((3 : Polynomial F) * H).eval 27 / H.eval 27,
      (C (3 : F)⁻¹ * H).eval 27 / H.eval 27) = (3, 21) ∧
    ((3 : Polynomial F) * H + C (3 : F)⁻¹ * H).eval 27 / H.eval 27 = 24 := by
  simp [eval_H]
  decide

theorem edge_pair_two :
    (((3 : Polynomial F) * H^2).eval 27 / H.eval 27,
      (C (3 : F)⁻¹).eval 27 / H.eval 27) = (5, 25) ∧
    ((3 : Polynomial F) * H^2 + C (3 : F)⁻¹).eval 27 / H.eval 27 = 30 := by
  simp [eval_H]
  decide

theorem edge_pair_one :
    ((3 : Polynomial F).eval 27 / H.eval 27,
      (C (3 : F)⁻¹ * H^2).eval 27 / H.eval 27) = (8, 4) ∧
    ((3 : Polynomial F) + C (3 : F)⁻¹ * H^2).eval 27 / H.eval 27 = 12 := by
  simp [eval_H]
  decide

end Andreev.SampleField

#print axioms Andreev.SampleField.mix_eval_one
#print axioms Andreev.SampleField.mix_eval_of_ne_one
#print axioms Andreev.SampleField.mix_separates
#print axioms Andreev.SampleField.Z_eval_three
#print axioms Andreev.SampleField.Z_eval_twelve
#print axioms Andreev.SampleField.Z_separates
#print axioms Andreev.SampleField.Z_normalized_twenty_seven
#print axioms Andreev.SampleField.H_edge_values
#print axioms Andreev.SampleField.edge_anchor_pairs
#print axioms Andreev.SampleField.edge_pair_zero
#print axioms Andreev.SampleField.edge_pair_two
#print axioms Andreev.SampleField.edge_pair_one
