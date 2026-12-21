import PanelRowsTime
import IndependentTime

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

theorem RowTime.panelControls
    (r : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i)
    (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i)
    (hf : ∀ i, Fintype.card (F i) = 2 ^ m i)
    (hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i))
    (fit : ∀ i, 4 * panelLength (s i) (d i) ≤ Fintype.card (F i))
    (size : ∀ i, (T i).card = 2 * panelLength (s i) (d i))
    (site : ∀ i, (S i).site = Equiv.refl _)
    (transfer : ∀ i, (S i).TransferProperty (panelLength (s i) (d i))
      ((e i).reads ((e i).embed (big i) (space i)))) :
    ∃ c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hk i)
        ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (panelEmbedding (s i) (room i)),
      ControlTime x k (fun i => panelCoordNumber (d i)) num c := by
  refine r.independent (a := fun i => (e i).coord)
    (π := fun i => panelEmbedding (s i) (room i)) t.ops.size ops l.panelLength t.width
    (SizeTime.fin l.bound) l.panelCoordSize num t.bits ?_ ?_ size ?_ hf hk _ ?_ transfer
  · simpa only [site, Equiv.refl_apply] using l.inputLocations
  · simpa only [site, Equiv.refl_apply] using l.panelLocations t.width room
  · intro i
    rw [size i, ← hf i]
    have := fit i
    omega
  · intro i v j
    rw [site i]
    exact (e i).reads_input _ _ _

#print axioms RowTime.panelControls

end Andreev.Bit
