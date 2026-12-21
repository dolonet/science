import ChooseFactors
import FactorReadout

/-! Evaluation tables for the complete product and the forward trace. -/

namespace Andreev.Bit

open Polynomial Andreev.Digits
open scoped BigOperators

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {C E : I → Type} [∀ i, Fintype (C i)] [∀ i, Field (E i)]
  {c : ∀ i, Numbering (C i)} {z : ∀ i, Numbering (E i)}
  {H : ∀ i, C i → Polynomial (E i)}

theorem FieldTime.productValues (field : FieldTime x z) (size : SizeTime x c)
    (values : MatrixTime x c z z (fun i j a => (H i j).eval a)) :
    MapTime x z z (fun i a => (∏ j, H i j).eval a) := by
  refine MapTime.build _ field.size field.size ?_
  intro J B _ y s a env ha
  have ops := field.pull s env
  simp only [eval_prod]
  refine ops.prod (size.pull s env) (fun k j => (H (s k) j).eval (a k)) ?_
  intro L D _ w r j envJ hj
  have width := ops.size.pull r envJ
  exact ((values.pull s env).pull r envJ).apply width width hj (ha.pull r envJ)

theorem FieldTime.traceValues (field : FieldTime x z) (size : SizeTime x c)
    (values : MatrixTime x c z z (fun i j a => (H i j).eval a))
    {g : ∀ i, (E i)ˣ} (anchor : ValueTime x z (fun i => (g i : E i)))
    {d : ∀ i, C i → Fin 3} (digits : MapTime x c (fun _ => Numbering.fin 3) d) :
    MapTime x z z (fun i a => (Andreev.Digits.plus (H i) (g i) (d i) + minus (H i) (g i) (d i)).eval a) := by
  refine MapTime.build _ field.size field.size ?_
  intro J B _ y s a env ha
  have ops := field.pull s env
  have powerProduct (exponent : ℕ → ℕ)
      (time : ∀ (L : Type u) {D : Type} [Fintype D] {w : L → List D}
        (n : L → ℕ), WordTime w (fun l => marks (n l)) →
          WordTime w (fun l => marks (exponent (n l)))) :
      ValueTime y (fun k => z (s k))
        (fun k => ∏ j, (H (s k) j).eval (a k) ^ exponent (d (s k) j).val) := by
    refine ops.prod (size.pull s env) _ ?_
    intro L D _ w r j envJ hj
    have localOps := ops.pull r envJ
    have base := ((values.pull s env).pull r envJ).apply localOps.size localOps.size
      hj (ha.pull r envJ)
    have digit : WordTime w (fun l => marks (d (s (r l)) (j l)).val) :=
      ((digits.pull s env).pull r envJ).apply (WordTime.fixed w (marks 3)) hj
    exact localOps.pow base (time L _ digit)
  have first := powerProduct (fun n => n) (fun _ _ _ _ _ h => h)
  have second := powerProduct (fun n => 2 - n) (fun _ _ _ w _ h =>
    (WordTime.fixed w (marks 2)).sub h)
  have scale := anchor.pull s env
  simpa only [Andreev.Digits.plus, Andreev.Digits.minus, eval_add, eval_mul, eval_C,
    eval_prod, eval_pow, Units.val_inv_eq_inv_val] using
    ops.add (ops.mul scale first) (ops.mul (ops.inv scale) second)

#print axioms FieldTime.productValues
#print axioms FieldTime.traceValues

end Andreev.Bit
