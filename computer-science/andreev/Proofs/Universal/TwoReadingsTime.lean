import BuildGeometry
import RowTime
import ReadoutClock
import SelectSettings

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {w : ∀ i, X i → J i → F i}

/-- Any timed geometry can be reused with new weights. Its addresses and
the numbering of the auxiliary rows do not depend on these weights. -/
theorem GeometryTime.realizes (h : GeometryTime x e j f k g)
    (hw : MatrixTime x e j f w) (part : ∀ i, D i ⊕ R i ≃ X i) :
    ∃ S : ∀ i, RowSystem (F i) (K i) (X i) (g i).Aux (D i) (R i) (g i).T,
      RowTime x e (fun i => auxNumber (j i) (f i) (g i)) f k S ∧
      ∀ i, (S i).site = part i ∧ (S i).address = (g i).address ∧
        (S i).TransferProperty (lengthBound (Fintype.card (J i)) (Fintype.card (X i)))
          (neighbors (u i) (r i) (w i)) := by
  obtain ⟨s,hs,ok⟩ := h.settings hw
  refine ⟨fun i => (s i).rows (g i) (part i),
    ⟨h.xs,h.auxSize,h.address,h.readings hs part,h.auxiliary hs part⟩,?_⟩
  exact fun i => ⟨rfl,rfl,(s i).transfer_of_implements (g i) (part i) (ok i)⟩

/-- All symbol readings and all auxiliary tests, tabulated on the entire
extension field. The hypotheses describe computation of the input tables. -/
theorem QuadraticTime.twoReadings (h : QuadraticTime x f k q)
    (xs : SizeTime x e) (js : SizeTime x j)
    (hu : MapTime x e (fun i => (f i).option) (fun i a => u i a))
    (hr : ReflectionList x j f r) (hw : MatrixTime x e j f w)
    (part : ∀ i, D i ⊕ R i ≃ X i)
    (room : ∀ i, 4 * lengthBound (Fintype.card (J i)) (Fintype.card (X i)) ≤
      Fintype.card (F i)) :
    ∃ (T : ∀ i, Finset (K i)) (Y : I → Type) (z : ∀ i, Numbering (Y i))
      (S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)),
      RowTime x e z f k S ∧
      ∀ i, Finite (Y i) ∧ (T i).card = 2 * lengthBound (Fintype.card (J i)) (Fintype.card (X i)) ∧
        (S i).site = part i ∧
        (S i).TransferProperty (lengthBound (Fintype.card (J i)) (Fintype.card (X i)))
          (neighbors (u i) (r i) (w i)) := by
  obtain ⟨g,hg⟩ := h.geometry xs js hu hr room
  obtain ⟨S,hs,ok⟩ := hg.realizes hw part
  refine ⟨_,_,_,S,hs,?_⟩
  intro i
  exact ⟨inferInstance, by rw [Geometry.T_size, Geometry.size], (ok i).1, (ok i).2.2⟩

#print axioms GeometryTime.realizes
#print axioms QuadraticTime.twoReadings

end Andreev.Bit
