import OddAddressTime
import OddFront
import OddOffsetTime
import ShiftIndexTime
import OddTransfer
import AffineReadingsTime

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (F i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}

theorem Clock.blocks (h : Clock x f g) :
    MapTime x (fun i => siteNumber (d i)) (fun i => places (s i) (d i))
      (fun i z => block (s i) (d i) z) := by
  refine MapTime.build _ h.layout.siteSize h.siteSize ?_
  intro J B _ y r a env arg
  exact ValueTime.inr ((SizeTime.fin h.layout.bound).pull r env) arg

theorem Clock.rows [∀ i, CharP (F i) (p i)] (h : Clock x f g) (ext : QuadraticTime x f k q)
    (fit : ∀ i, 4 * spanSize (s i) (d i) ≤ Fintype.card (F i)) :
    ∃ (T : ∀ i, Finset (K i)) (Y : I → Type) (z : ∀ i, Numbering (Y i))
      (S : ∀ i, RowSystem (F i) (K i) (Place (s i) (d i)) (Y i) (Fin (s i))
        (PackSite (d i)) (T i)),
      RowTime x (fun i => places (s i) (d i)) z f k S ∧
        ∀ i, Finite (Y i) ∧ (T i).card = 2 * spanSize (s i) (d i) ∧
          (S i).site = Equiv.refl _ ∧ (S i).TransferProperty (spanSize (s i) (d i))
            (g i).reads := by
  have neg : ValueTime x f (fun _ => -2) := by
    simpa only [one_add_one_eq_two] using h.ops.neg (h.ops.add h.ops.one h.ops.one)
  exact ext.affineReadings (D := fun i => Fin (s i)) (R := fun i => PackSite (d i))
    (u := fun i => (g i).embed) (a := fun i => block (s i) (d i))
    (l := fun i => spanSize (s i) (d i))
    h.siteSize h.layout.siteSize (unitSize x) (offsets_size x) h.address h.blocks
    neg (fun i => (g i).neg_two) (fun i => (g i).separate)
    h.reflection h.front h.offsetsMap h.children
    (fun _ => Equiv.refl _) (fun i => span_cost (s i) (d i)) fit

#print axioms Clock.blocks
#print axioms Clock.rows

end Andreev.OddPack
