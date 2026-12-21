import SolveTime
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {k : ∀ i, Numbering (K i)}
  {n : I → ℕ} {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)}

/-- Check nonsingularity by comparing the pivot product with the identity entrywise. -/
theorem MatrixTime.nonsingular
    (h : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k M)
    (size : WordTime x (fun i => marks (n i))) (field : FieldTime x k) :
    WordTime x (fun i => [truthBit ((M i).det ≠ 0)]) := by
  let e := fun i => Numbering.fin (n i)
  have dim : SizeTime x e := size
  let product := fun i => M i * pivotMatrix (e i) (e i) (M i)
  have timed : MatrixTime x e e k product :=
    h.mul (h.pivot dim dim field) dim dim dim field
  have test : TestTime x (fun i => (e i).prod (e i))
      (fun i z => product i z.1 z.2 = (1 : Matrix (Fin (n i)) (Fin (n i)) (K i)) z.1 z.2) := by
    refine TestTime.build _ (dim.prod dim) ?_
    intro J B _ y s z env arg
    have d := dim.pull s env
    have t := field.pull s env
    have row := arg.fst d
    have col := arg.snd d
    have diagonal := (row.eq col).cond t.one t.zero
    have identity : ValueTime y (fun j => k (s j))
        (fun j => (1 : Matrix (Fin (n (s j))) (Fin (n (s j))) (K (s j))) (z j).1 (z j).2) := by
      refine diagonal.congr (fun _ => rfl) ?_
      intro j
      by_cases hj : (z j).1 = (z j).2 <;> simp [Matrix.one_apply, hj]
    exact ((timed.pull s env).apply d t.size row col).eq identity
  refine (test.all (dim.prod dim)).congr (fun _ => rfl) ?_
  intro i
  have criterion : (∀ z : Fin (n i) × Fin (n i),
      product i z.1 z.2 = (1 : Matrix (Fin (n i)) (Fin (n i)) (K i)) z.1 z.2) ↔
      (M i).det ≠ 0 := by
    constructor
    · intro entries hz
      have hp : product i = 1 := Matrix.ext fun r c => entries (r, c)
      have hd := congrArg Matrix.det hp
      rw [show (product i).det = (M i).det * (pivotMatrix (e i) (e i) (M i)).det
        from Matrix.det_mul _ _, hz, zero_mul, Matrix.det_one] at hd
      exact zero_ne_one hd
    · intro hd z
      have hu : IsUnit (M i).det := isUnit_iff_ne_zero.mpr hd
      have hp : product i = 1 := by
        calc
          product i = (product i * M i) * (M i)⁻¹ :=
            (Matrix.mul_nonsing_inv_cancel_right _ _ hu).symm
          _ = M i * (M i)⁻¹ := by rw [show product i * M i = M i from pivotMatrix_mul _ _ _]
          _ = 1 := Matrix.mul_nonsing_inv _ hu
      exact congrArg (fun N => N z.1 z.2) hp
  simp only [criterion]

#print axioms Andreev.Bit.MatrixTime.nonsingular

end Andreev.Bit
