import DirectCells
import DirectLabelTime
import DirectPlaneTime
import TraceListing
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
  [∀ i, CharP (K i) 2] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  {hK : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {T : ∀ i, Finset (K i)} {Y : I → Type} [∀ i, Fintype (Y i)] {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i) ⊕ Fin (s i)) (T i)}
  {big : ∀ i, 2 * s i < 2 ^ d i} {space : ∀ i, d i + 12 ≤ m i}
  {room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i}
  {cap r n g : I → ℕ} {Z : ∀ i, Finset (K i)}
open Andreev.Network Andreev.Projection Andreev.Unroll
variable {C : ∀ i, RawCircuit (r i + n i) (g i)} {hg : ∀ i, g i ≤ s i}
  {p : ∀ i, Fin (r i) → Bit} {v : ∀ i, Fin (n i) → Bool}

theorem RowTime.directListing
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i)
    (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (ht : ∀ i, (S i).TransferProperty (panelLength (s i) (d i))
      ((e i).reads ((e i).embed (big i) (space i))))
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (hd : ∀ i, Disjoint (T i) (Z i))
    (hk : ∀ i, (Z i).card + panelLength (s i) (d i) = cap i + 1)
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i)
    (cut : ∀ i, r i + n i ≤ s i) :
    ∃ a : ∀ i, TraceTable (K i) (Fin (r i)) (n i) (cap i)
        (fun p y => (C i).accepted (Fin.append (readPins p) y)),
      TraceListing x k (fun i => Numbering.fin (r i)) num a ∧
      ∀ i p y (U : Poly (K i) (panelLength (s i) (d i))), (S i).polyAuxiliary U.val = 0 →
        (S i).polyFirst U.val = fixedArray (e i) (d i) (C i) (hg i) p y.val →
        (((a i).equiv p).symm y).val.val = Andreev.rootProduct (Z i) * U.val := by
  choose a address sw label plane cells inv using fun i =>
    direct_trace (S i) (e i) (big i) (space i) (room i) (ht i) (C i) (hg i) (cut i)
      (Z i) (hd i) (panelLength_pos _ _) (hk i)
  have addr := rows.panelAddress ops.size l
  refine ⟨a, ⟨rs, ?_, ?_, ?_, ?_, ?_⟩, inv⟩
  · simp only [address]
    exact addr.comp (right_slot_time rs ns l.bound cut) ns l.bound ops.size
  · simp only [sw]
    exact addr.comp (left_slot_time rs l.bound cut) rs l.bound ops.size
  · intro b
    simp only [label]
    exact rows.directLabel t.ops ops l zeros rs ns cut b
  · simp only [plane]
    exact rows.directPlanes ops t l zeros rs cut (fun i => by have := room i; omega)
  · simp only [cells]
    exact rows.directCells ops t l big room zeros rs circuit hg

#print axioms RowTime.directListing

end Andreev.Bit
