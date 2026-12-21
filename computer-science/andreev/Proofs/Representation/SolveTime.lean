import PivotProof
import PivotTime
import PrefixBasis

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)}
  {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]

theorem MatrixTime.solution (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {b : ∀ i, R i → K i} (hb : MapTime x e k b) :
    MapTime x f k (fun i => pivotMatrix (e i) (f i) (M i) *ᵥ b i) :=
  (h.pivot rows cols field).mulVec cols rows field hb

theorem MatrixTime.consistent (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {b : ∀ i, R i → K i} (hb : MapTime x e k b) :
    WordTime x (fun i => [truthBit (∃ z, M i *ᵥ z = b i)]) := by
  let rhs := fun i => M i *ᵥ (pivotMatrix (e i) (f i) (M i) *ᵥ b i)
  have check := h.mulVec rows cols field (h.solution rows cols field hb)
  have test : TestTime x e (fun i r => rhs i r = b i r) := by
    refine TestTime.build _ rows ?_
    intro J B _ y s v env arg
    have sz := field.size.pull s env
    exact ((check.pull s env).apply sz arg).eq ((hb.pull s env).apply sz arg)
  refine (test.all rows).congr (fun _ => rfl) ?_
  intro i
  have he : (∀ r, rhs i r = b i r) ↔ ∃ z, M i *ᵥ z = b i :=
    (show (∀ r, rhs i r = b i r) ↔ rhs i = b i from ⟨fun h => funext h, fun h => congrFun h⟩).trans (pivot_iff (e i) (f i) (M i) (b i)).symm
  simp only [he]

theorem MatrixTime.memSpan (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {b : ∀ i, R i → K i} (hb : MapTime x e k b) :
    WordTime x (fun i => [truthBit (b i ∈ Submodule.span (K i) (Set.range (fun c r => M i r c)))]) := by
  refine (h.consistent rows cols field hb).congr (fun _ => rfl) ?_
  intro i
  exact congrArg (fun p => [truthBit p])
    (propext (mem_span_range_iff_exists_mulVec (fun c r => M i r c) (b i)).symm)

theorem MatrixTime.uniqueSolution (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    {b : ∀ i, R i → K i} (hb : MapTime x e k b)
    {a : ∀ i, C i → K i} (spec : ∀ i z, M i *ᵥ z = b i ↔ z = a i) :
    MapTime x f k a := by
  have he : (fun i => pivotMatrix (e i) (f i) (M i) *ᵥ b i) = a := by
    funext i
    exact (spec i _).mp ((pivot_iff _ _ _ _).mp ⟨_,(spec i _).mpr rfl⟩)
  rw [← he]
  exact h.solution rows cols field hb

#print axioms MatrixTime.solution
#print axioms MatrixTime.consistent
#print axioms MatrixTime.memSpan
#print axioms MatrixTime.uniqueSolution

end Andreev.Bit
