import AffineReadingsTime
import ArrayMaps
import PointAddressTime
import PrivateWeightTime
import ChildWeightTime
import TranslateTime
import PanelLength

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (F i)]
  [∀ i, CharP (F i) 2] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}

/-- The system includes all private, block, and check sites. The partition
is the identity, so each data index already has its intended address. -/
theorem QuadraticTime.panelRows (h : QuadraticTime x f k q)
    (t : FrameTime x f num e) (l : LayoutTime x s d) (big : ∀ i, 2 * s i < 2 ^ d i)
    (space : ∀ i, d i + 12 ≤ m i)
    (fit : ∀ i, 4 * panelLength (s i) (d i) ≤ Fintype.card (F i)) :
    ∃ (T : ∀ i, Finset (K i)) (Y : I → Type) (z : ∀ i, Numbering (Y i))
      (S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
        (PackSite (d i) ⊕ Fin (s i)) (T i)),
      RowTime x (fun i => pointNumber (s i) (d i)) z f k S ∧
        ∀ i, Finite (Y i) ∧ (T i).card = 2 * panelLength (s i) (d i) ∧
          (S i).site = Equiv.refl _ ∧ (S i).TransferProperty (panelLength (s i) (d i))
            ((e i).reads ((e i).embed (big i) (space i))) := by
  have wide (i : I) : 2 ≤ m i := by have := space i; omega
  have bools : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have offsets : SizeTime x (fun _ => offsetNumber) := WordTime.fixed x _
  exact h.affineReadings (D := fun i => Fin (s i))
    (R := fun i => PackSite (d i) ⊕ Fin (s i))
    (u := fun i => (e i).embed (big i) (space i)) (a := fun i => blockPoint (s i) (d i))
    (l := fun i => panelLength (s i) (d i))
    l.pointSize l.siteSize bools offsets (t.embed l big space) l.blockLocations
    t.alpha (fun i => (e i).alpha_ne_zero (wide i)) (fun i => (e i).separate (big i) (space i))
    (t.translate l wide) (t.oldWeight l) (t.offset l) (t.childWeight l)
    (fun _ => Equiv.refl _) (fun i => panelLength_cost (s i) (d i)) fit

#print axioms QuadraticTime.panelRows

end Andreev.Bit
