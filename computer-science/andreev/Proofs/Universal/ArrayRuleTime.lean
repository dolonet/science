import PointCases
import ReadBitsTime
import StoreRecordTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)] {f : ∀ i, Numbering (F i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  {v w : ∀ i, F i} {a : ∀ i, PackSite (d i)} {j : ∀ i, PackPoint (s i) (d i)}

theorem FrameTime.blockRule (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i)
    (site : ValueTime x (fun i => siteNumber (d i)) a) (hv : ValueTime x f v)
    (hw : ValueTime x f w) :
    WordTime x (fun i => [truthBit ((e i).ArrayRule (big i) (room i)
      (.inr (.inl (a i))) (v i) (w i))]) := by
  have own := t.bits.unpackRecord t.width l room hv
  have back := t.ops.recordField (r := fun i => (e i).unpackRecord (room i) (v i))
    t.alpha l own
  have localTime : SiteTime x s d a (fun i => (e i).unpackRecord (room i) (v i))
      (fun i => (e i).panelRead (room i) (w i)) :=
    ⟨l,site,own,t.bits.panelRead t.width l room hw⟩
  exact (back.eq hv).truthAnd (localTime.check big)

theorem FrameTime.arrayRule (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i)
    (arg : ValueTime x (fun i => pointNumber (s i) (d i)) j) (hv : ValueTime x f v)
    (hw : ValueTime x f w) :
    WordTime x (fun i => [truthBit ((e i).ArrayRule (big i) (room i) (j i) (v i) (w i))]) := by
  refine l.pointCases arg
    (fun i p => [truthBit ((e i).ArrayRule (big i) (room i) p (v i) (w i))]) ?_ ?_ ?_
  · intro J g _ _
    exact (((hv.eq t.ops.zero).truthOr (hv.eq t.ops.one)).truthAnd
      (hw.eq t.ops.zero)).reindex g
  · intro J g b h
    exact (t.pull g (WordTime.self _)).blockRule (l.reindex g) (fun z => big (g z))
      (fun z => room (g z)) h (hv.pull g (WordTime.self _)) (hw.pull g (WordTime.self _))
  · intro J g _ _
    exact (hv.eq t.ops.zero).reindex g

#print axioms FrameTime.blockRule
#print axioms FrameTime.arrayRule

end Andreev.Bit
