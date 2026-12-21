import PlainSystem
import TimedFactors
import SolveTime

namespace Andreev.Bit

open Andreev.Two Matrix

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

theorem GeometryTime.plainMatrix (h : GeometryTime x e j f k g) :
    MatrixTime x (fun i => (e i).prod (e i)) (fun i => batchNumber (X i)) f
      (fun i => (g i).plainMatrix) := by
  refine MatrixTime.build _ (h.xs.prod h.xs) h.xs.batch h.field.base.size ?_
  intro T B _ y s p a env hp ha
  have d := h.pull s env
  have z := d.vK ha
  apply d.field.descend
  simp only [Geometry.plainMatrix_apply]
  exact d.field.ext.mul (d.plain z) (d.frac (hp.fst d.xs) (hp.snd d.xs) z z)

theorem GeometryTime.localRhs (h : GeometryTime x e j f k g)
    {v : ∀ i, J i × Batch (X i) → F i}
    (hv : MapTime x (fun i => pairNumber (X i) (j i)) f v) :
    MapTime x (fun i => (e i).prod (e i)) f (fun i => (g i).localRhs (v i)) := by
  refine MapTime.build _ (h.xs.prod h.xs) h.field.base.size ?_
  intro T B _ y s p env hp
  have d := h.pull s env
  unfold Geometry.localRhs
  apply d.field.base.neg
  refine d.field.base.sum (d.js.prod d.xs.batch) _ ?_
  intro W C _ z w a top ha
  have d' := d.pull w top
  have point := d'.t.apply d'.field.ext.size ha
  have weight := ((hv.pull s env).pull w top).apply d'.field.base.size ha
  have index := hp.pull w top
  have coeff := d'.frac (index.fst d'.xs) (index.snd d'.xs) point point
  have prod := d'.field.ext.mul (d'.plain point) (d'.field.lift weight)
  exact d'.field.trace (d'.field.ext.mul prod coeff)

theorem GeometryTime.compensate (h : GeometryTime x e j f k g)
    {v : ∀ i, J i × Batch (X i) → F i}
    (hv : MapTime x (fun i => pairNumber (X i) (j i)) f v) :
    ∃ a : ∀ i, Batch (X i) → F i, MapTime x (fun i => batchNumber (X i)) f a ∧
      ∀ i, (g i).plainMatrix *ᵥ a i = (g i).localRhs (v i) := by
  refine ⟨_,h.plainMatrix.solution (h.xs.prod h.xs) h.xs.batch h.field.base (h.localRhs hv),?_⟩
  intro i
  exact (pivot_iff _ _ _ _).mp ((g i).plain_consistent (v i))

#print axioms GeometryTime.plainMatrix
#print axioms GeometryTime.localRhs
#print axioms GeometryTime.compensate

end Andreev.Bit
