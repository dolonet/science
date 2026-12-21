import PanelControls
import PanelTable
import ArrayRuleTime
import RequireDataTime
import ListClock
import SwitchListTime
import PadRows
import AddressSetTime
import ControlAddress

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

/-- Decide membership of an arbitrary symbol at a row of the padded panel. -/
theorem ControlTime.panelCells
    (ct : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (prog : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u) :
    TestTime x (fun i => (k i).prod (k i))
      (fun i a => a.2 ∈ Andreev.paddedRow (c i).kept (Z i)
        ((c i).lists ((e i).ArrayRule (big i) (room i)) (u i)) a.1) := by
  have fs := t.ops.size
  have ks := ops.size
  have rule : TestTime x (fun i => (pointNumber (s i) (d i)).prod ((f i).prod (f i)))
      (fun i a => (e i).ArrayRule (big i) (room i) a.1 a.2.1 a.2.2) := by
    refine TestTime.build _ (l.pointSize.prod (fs.prod fs)) ?_
    intro J B _ y g a env arg
    have width := fs.pull g env
    have readings := arg.snd (width.prod width)
    exact (t.pull g env).arrayRule (l.pull g env) (fun j => big (g j))
      (fun j => room (g j)) (arg.fst (width.prod width))
      (readings.fst width) (readings.snd width)
  have data : MapTime x (fun i => Numbering.fin (s i))
      (fun i => pointNumber (s i) (d i)) (fun i j => (S i).site (.inl j)) := by
    simpa only [site, Equiv.refl_apply] using l.inputLocations
  have root : MapTime x k k (fun i a => squareRoot a) := by
    refine MapTime.build _ ks ks ?_
    intro J B _ y g a env arg
    exact (ops.pull g env).squareRoot arg
  have localCells := rows.localLists t.ops ks root
    (TestTime.requireData l.pointSize (SizeTime.fin l.bound) t.ops data rule)
  exact ops.paddedRows (ct.kept ks) zeros
    (ct.lists ops t.width (rows.addressSet ks) localCells prog)

#print axioms Andreev.Bit.ControlTime.panelCells

end Andreev.Bit
