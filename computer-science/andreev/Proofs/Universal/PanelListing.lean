import PanelCells
import PanelLabelTime
import PlaneTime
import TraceListing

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
  {room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i}
  {c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hK i)
    ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (panelEmbedding (s i) (room i))}
  {cap : I → ℕ}
  {Z : ∀ i, Finset (K i)} {u : ∀ i, (c i).switches → Bit}

theorem ControlTime.panelListing
    (ct : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (hd : ∀ i, Disjoint (c i).kept (Z i))
    (hk : ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1) :
    ∃ r : ∀ i, TraceTable (K i) (c i).switches (s i) (cap i)
        (panelAccepts (big i) (c i).shift),
      TraceListing x k (fun i => switchNumber (k i) (c i).switches) num r ∧
      (∀ i u v, (((r i).equiv u).symm v).val.val = Andreev.rootProduct (Z i) *
        ((c i).answer ((e i).packArray v.val
          (runRecords (toPanel ((c i).shift u)) v.val)) u).val) := by
  choose r addr sw label planes cells inv _read using fun i =>
    panel_table (c i) (site i) (Z i) (hd i) (panelLength_pos _ _) (hk i)
  have size := ct.switchSize ops.size
  refine ⟨r,⟨size,?_,?_,?_,?_,?_⟩,inv⟩
  · simp only [addr]
    exact rows.panelAddress ops.size l
  · simp only [sw]
    exact ct.switchAddress ops.size
  · intro b
    simp only [label]
    exact rows.panelLabel t.ops ops l zeros b
  · simp only [planes]
    exact ct.planes ops t.width (rows.addressSet ops.size) zeros
  · simp only [cells]
    have zero : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num)
        (fun _ _ => (0 : Bit)) := by
      refine MapTime.build _ size (WordTime.fixed x _) ?_
      intro J B _ y g j _ _
      exact WordTime.fixed y (marks (num.rank 0).val)
    exact ct.panelCells rows ops t l site zeros zero

#print axioms ControlTime.panelListing

end Andreev.Bit
