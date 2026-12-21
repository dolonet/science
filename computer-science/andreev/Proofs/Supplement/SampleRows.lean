import SampleCharacter
import SampleDiscriminant
import SampleGood
import SampleChange
import SampleFactors
import CostJohnson

namespace Andreev.SampleField

open Polynomial Andreev.Bit Andreev.Dickson

theorem no_pair {A B : Polynomial F} (prod : A*B = H^2) (ha : A.eval 3 = 3) :
    A+B ≠ mix ∧ A+B ≠ Z := by
  constructor
  · intro h
    apply mix_separates.2
    rw [← h]
    exact eval_add_eq_of_eval_H_eq prod ha mix_separates.1
  · intro h
    apply Z_separates.2
    rw [← h]
    exact eval_add_eq_of_eval_H_eq prod ha Z_separates.1

theorem cutoff : DG285.Plane.johnson 31 = 1 ∧ 3*9 < 31 := by decide

def left (x : F) := 1 / (1 - x)
def right (x : F) := 2 - 4 / x

theorem row_path :
    (right 3, right 11, right 27) = (11,27,3) ∧
    left 3 ≠ 27 ∧ left (left 3) ≠ 27 ∧ left 3 = 15 ∧ right 15 = 10 := by decide

noncomputable def values (P : Polynomial F) := (P.eval 3, P.eval 15, P.eval 10)

theorem row_sums :
    values first = (24,1,28) ∧ values second = (24,23,24) ∧
    values tilted = values second := by
  simp only [values,first,second,tilted,correction,W,eval_mul,eval_add,eval_sub,eval_pow,
    eval_C,eval_X,eval_ofNat,eval_H,eval_G]
  decide

theorem changed_pair :
    (((3 : Polynomial F)*W).eval 15 / W.eval 15,
      (C (3 : F)⁻¹*W).eval 15 / W.eval 15) = (3,21) ∧
    (((3 : Polynomial F)*H*W).eval 15 / W.eval 15,
      (C (3 : F)⁻¹*G).eval 15 / W.eval 15) = (12,13) := by
  simp only [W,eval_mul,eval_C,eval_ofNat,eval_H,eval_G]
  decide

theorem tilted_pass (χ : Fˣ →* Multiplicative (ZMod 3)) :
    tilted.eval 3 = J (Units.mk0 (3 : F) (by decide)) ∧
    (∀ x, W.eval x ≠ 0 ∧
      tilted.eval x / W.eval x ∈ rows (RingHom.id F) false χ false ∪
        rows (RingHom.id F) false χ true) ∧
    ¬ ∃ A B, A+B = tilted ∧ A*B = W^2 := by
  refine ⟨?_,?_,?_⟩
  · simp only [tilted,second,correction,W,eval_mul,eval_add,eval_sub,eval_pow,eval_C,
      eval_X,eval_ofNat,eval_H,eval_G,J,Units.val_inv_eq_inv_val,Units.val_mk0]
    decide
  · intro x
    have ht := Finset.mem_image_of_mem (fun t => tilted.eval t / W.eval t) (Finset.mem_univ x)
    rw [tilted_image] at ht
    rw [← good_eq]
    exact ⟨by rw [W,eval_mul]; exact mul_ne_zero (H_ne_zero _) (G_ne_zero _),
      (Finset.mem_sdiff.mp ht).1⟩
  · rintro ⟨A,B,h,hp⟩
    exact no_tilted_pair A B h hp

#print axioms Andreev.SampleField.no_pair
#print axioms Andreev.SampleField.cutoff
#print axioms Andreev.SampleField.row_path
#print axioms Andreev.SampleField.row_sums
#print axioms Andreev.SampleField.changed_pair
#print axioms Andreev.SampleField.tilted_pass

end Andreev.SampleField
