import SampleRows
import Mathlib.Tactic.ComputeDegree

namespace Andreev.SampleField

open Polynomial Andreev.Bit Andreev.Dickson

local instance (a : F) : Decidable (Cube a) :=
  inferInstanceAs (Decidable (∃ y : F, a = y ^ 3))

variable {χ : Fˣ →* Multiplicative (ZMod 3)}

theorem nonzero_row {a z : F} (ha : a ≠ 0) (hn : charValue χ a ≠ 0)
    (hz : z = a + a⁻¹) : z ∈ rows (RingHom.id F) false χ true := by
  let u := Units.mk0 a ha
  have ne : χ u ≠ 1 := by
    intro h
    apply hn
    change charValue χ (u : F) = 0
    rw [charValue_unit,h]
    rfl
  refine mem_rows.mpr ⟨u,?_,by simp [ne],?_⟩
  · change u ^ Fintype.card F = u
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,FiniteField.pow_card]
  · change J u = z
    rw [J,Units.val_inv_eq_inv_val,hz]
    rfl

theorem digits (ker : Kernel χ) (anchor : charValue χ 3 = 1) :
    (charValue χ (3 * H.eval 3), charValue χ (3 * H.eval 15),
      charValue χ (3 * H.eval 10)) = (1,1,-1) ∧
    charValue χ (3 * H.eval 10) - charValue χ (3 * H.eval 15) = 1 ∧
    charValue χ 3 - charValue χ 3 = 0 := by
  simp only [eval_H,charValue_formula ker anchor]
  decide

theorem all_unequal (ker : Kernel χ) (anchor : charValue χ 3 = 1) :
    ∀ x ∈ ({3,15,10} : Finset F),
      tilted.eval x / W.eval x ∈ rows (RingHom.id F) false χ true := by
  intros x hx
  have ne : charValue χ (3 * H.eval x) ≠ 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;>
      simp only [eval_H,charValue_formula ker anchor] <;> decide
  refine nonzero_row (mul_ne_zero (by decide : (3 : F) ≠ 0) (H_ne_zero x)) ne ?_
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;>
    simp only [tilted,second,correction,W,eval_mul,eval_add,eval_sub,eval_pow,
      eval_C,eval_X,eval_ofNat,eval_H,eval_G] <;> decide

theorem short_example (ker : Kernel χ) (anchor : charValue χ 3 = 1) :
    Z.degree = 6 ∧ Z.eval 27 / H.eval 27 ∈ rows (RingHom.id F) false χ true ∧
    ∀ x, Z.eval x / H.eval x ∈ good := by
  refine ⟨?_,nonzero_row (by decide : (12 : F) ≠ 0)
    (character_twelve_nonzero ker anchor) ?_,?_⟩
  · unfold Z
    compute_degree
    all_goals decide
  · rw [Z_normalized_twenty_seven.1]
    decide
  · intro x
    have ht := Finset.mem_image_of_mem (fun t => Z.eval t / H.eval t) (Finset.mem_univ x)
    rw [Z_image] at ht
    exact (Finset.mem_sdiff.mp ht).1

def colorings : Finset (ZMod 3 × ZMod 3) :=
  Finset.univ.filter (fun v => v.1 ≠ 0 ∧ v.1 ≠ v.2)

theorem color_count :
    colorings.card = 4 ∧ colorings.filter (fun v => v.1 = 1) = {(1,0),(1,2)} ∧
      (1 : ZMod 3) - 0 = 1 ∧ (1 : ZMod 3) - 2 = -1 := by decide

#print axioms Andreev.SampleField.nonzero_row
#print axioms Andreev.SampleField.digits
#print axioms Andreev.SampleField.all_unequal
#print axioms Andreev.SampleField.short_example
#print axioms Andreev.SampleField.color_count

end Andreev.SampleField
