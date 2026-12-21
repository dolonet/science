import AffineWeightsTime
import AffineMapsTime
import AffineTransfer
import TwoReadingsTime
import HideTime

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X U J E D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (F i)]
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (E i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (U i)}
  {j : ∀ i, Numbering (J i)} {b : ∀ i, Numbering (E i)}
  {q : ∀ i, SquareField (F i) (K i)}
  {u : ∀ i, X i ↪ F i} {a : ∀ i, U i ↪ X i} {ξ : ∀ i, F i}
  {r : ∀ i, J i → Reflection (F i)} {w : ∀ i, X i → J i → F i}
  {d : ∀ i, E i → F i} {t : ∀ i, U i → E i → F i}

/-- The two intermediate readings become auxiliary tests. Both the
membership filter and the target operator use the original site set. -/
theorem QuadraticTime.affineReadings (h : QuadraticTime x f k q)
    (xs : SizeTime x e) (us : SizeTime x z) (js : SizeTime x j) (es : SizeTime x b)
    (hu : MapTime x e f (fun i y => u i y)) (ha : MapTime x z e (fun i v => a i v))
    (hz : ValueTime x f ξ) (nz : ∀ i, ξ i ≠ 0) (sep : ∀ i, Separate (u i) (ξ i))
    (hr : ReflectionList x j f r) (hw : MatrixTime x e j f w)
    (hd : MapTime x b f d) (ht : MatrixTime x z b f t)
    (p : ∀ i, D i ⊕ R i ≃ X i) {l : I → ℕ}
    (size : ∀ i, l i = cost (Fintype.card (J i)) (Fintype.card (X i))
      (Fintype.card (U i)) (Fintype.card (E i)))
    (room : ∀ i, 4 * l i ≤ Fintype.card (F i)) :
    ∃ (T : ∀ i, Finset (K i)) (Y : I → Type) (c : ∀ i, Numbering (Y i))
      (S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)),
      RowTime x e c f k S ∧ ∀ i, Finite (Y i) ∧ (T i).card = 2 * l i ∧
        (S i).site = p i ∧ (S i).TransferProperty (l i)
          (targetMap (u i) (a i) (ξ i) (r i) (w i) (d i) (t i)) := by
  classical
  have le (i : I) : lengthBound (Fintype.card (Family (J i) (E i)))
      (Fintype.card (AllSites (X i) (U i))) = l i :=
    (cost_eq (X i) (U i) (J i) (E i)).trans (size i).symm
  let part (i : I) : D i ⊕ (R i ⊕ (U i ⊕ U i)) ≃ AllSites (X i) (U i) :=
    (Equiv.sumAssoc (D i) (R i) (U i ⊕ U i)).symm.trans (Equiv.sumCongr (p i) (Equiv.refl _))
  have hs := h.base.allSites xs us hu ha hz nz sep
  have hm := h.base.affineMaps js es hr hz nz hd
  have hw' := h.base.affineWeights xs us js es hu ha hz hr hw hd ht
  obtain ⟨T,Y,c,S,time,ok⟩ := h.twoReadings (xs.affineSites us) (js.affineMaps es)
    hs hm hw' part (fun i => by rw [le]; exact room i)
  refine ⟨T,_,_,_,time.hide xs (us.sum us) h.base h.ext.size p,?_⟩
  intro i
  obtain ⟨fy,card,_,trans⟩ := ok i
  rw [le] at card trans
  let N := extended (u i) (a i) (ξ i) (nz i) (sep i) (r i) (w i) (d i) (t i)
  let g := added (u i) (a i) (ξ i) (d i) (t i)
  have mid := middle_row (u i) (a i) (ξ i) (nz i) (sep i) (r i) (w i) (d i) (t i)
  have last := last_row (u i) (a i) (ξ i) (nz i) (sep i) (r i) (w i) (d i) (t i)
  refine ⟨inferInstance,card,rfl,hide_transfer (S i) (p i) trans (unique_fill N g mid last) ?_⟩
  exact fill_correct N g mid last (a i) (neighbors (finiteSites (u i)) (r i) (w i))
    (first_row (u i) (a i) (ξ i) (nz i) (sep i) (r i) (w i) (d i) (t i))

#print axioms QuadraticTime.affineReadings

end Andreev.Bit
