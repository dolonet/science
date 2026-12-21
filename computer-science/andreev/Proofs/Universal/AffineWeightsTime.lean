import BlockTables
import KeepWeights
import MarkWeights

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F X U J E : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (F i)]
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (J i)] [∀ i, Fintype (E i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (U i)}
  {j : ∀ i, Numbering (J i)} {b : ∀ i, Numbering (E i)}
  {u : ∀ i, X i ↪ F i} {a : ∀ i, U i ↪ X i} {ξ : ∀ i, F i}
  {r : ∀ i, J i → Reflection (F i)} {w : ∀ i, X i → J i → F i}
  {d : ∀ i, E i → F i} {t : ∀ i, U i → E i → F i}

theorem FieldTime.affineWeights (h : FieldTime x f)
    (xs : SizeTime x e) (us : SizeTime x z) (js : SizeTime x j) (es : SizeTime x b)
    (hu : MapTime x e f (fun i y => u i y)) (ha : MapTime x z e (fun i v => a i v))
    (hz : ValueTime x f ξ) (hr : ReflectionList x j f r) (hw : MatrixTime x e j f w)
    (hd : MapTime x b f d) (ht : MatrixTime x z b f t) :
    MatrixTime x (fun i => affineSitesNumber (e i) (z i))
      (fun i => affineMapsNumber (j i) (b i)) f
      (fun i => weights (u i) (a i) (ξ i) (r i) (w i) (d i) (t i)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have ps := two.prod two
  have fs := js.affineMaps es
  refine MatrixTime.joinRows xs (us.sum us) fs h.size ?_ ?_
  · refine MatrixTime.joinCols xs js (ps.sum es) h.size ?_ ?_
    · exact h.keepOld xs js hu hr hw
    · refine MatrixTime.joinCols xs ps es h.size ?_ ?_
      · exact h.firstMarks xs us hu ha hz
      · exact MatrixTime.zero xs es h
  · refine MatrixTime.joinRows us us fs h.size ?_ ?_
    · refine MatrixTime.joinCols us js (ps.sum es) h.size ?_ ?_
      · exact MatrixTime.zero us js h
      · refine MatrixTime.joinCols us ps es h.size ?_ ?_
        · exact h.middleMarks xs us hu ha hz
        · exact MatrixTime.zero us es h
    · refine MatrixTime.joinCols us js (ps.sum es) h.size ?_ ?_
      · exact MatrixTime.zero us js h
      · refine MatrixTime.joinCols us ps es h.size ?_ ?_
        · exact MatrixTime.zero us ps h
        · exact h.keepLast xs us es hu ha hz hd ht

#print axioms FieldTime.affineWeights

end Andreev.Bit
