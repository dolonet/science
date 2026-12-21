import TapTest
import CompactTable
import TraceBuild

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
  {c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hK i)
    ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (Compact.project (big i) (room i))}
  {cap : I → ℕ}
  {Z : ∀ i, Finset (K i)} {u : ∀ i, (c i).switches → Bit}

open Andreev.Network Andreev.Unroll

/-- Decide membership of an arbitrary symbol at a row of the padded panel. -/
theorem ControlTime.compactCells
    (ct : ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (prog : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u) :
    TestTime x (fun i => (k i).prod (k i))
      (fun i a => a.2 ∈ Andreev.paddedRow (c i).kept (Z i)
        ((c i).lists (Compact.test (e i) (big i) (room i)) (u i)) a.1) := by
  have fs := t.ops.size
  have ks := ops.size
  have rule : TestTime x (fun i => (pointNumber (s i) (d i)).prod ((f i).prod (f i)))
      (fun i a => Compact.test (e i) (big i) (room i) a.1 a.2.1 a.2.2) := by
    refine TestTime.build _ (l.pointSize.prod (fs.prod fs)) ?_
    intro J B _ y g a env arg
    have width := fs.pull g env
    have readings := arg.snd (width.prod width)
    exact (t.pull g env).compactTest (l.pull g env) (fun j => big (g j))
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

theorem ControlTime.compactListing
    (ct : ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (hd : ∀ i, Disjoint (c i).kept (Z i))
    (hk : ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1) :
    ∃ r : ∀ i, TraceTable (K i) (c i).switches (s i) (cap i)
        (Compact.selected (big i) (c i).shift),
      TraceListing x k (fun i => switchNumber (k i) (c i).switches) num r ∧
      (∀ i u v, (((r i).equiv u).symm v).val.val = Andreev.rootProduct (Z i) *
        ((c i).answer ((e i).packArray v.val
          (runRecords (Compact.controls ((c i).shift u)) v.val)) u).val) := by
  choose r addr sw label planes cells inv _read using fun i =>
    Compact.table (c i) (site i) (Z i) (hd i) (panelLength_pos _ _) (hk i)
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
    exact ct.compactCells rows ops t l site zeros zero

theorem ControlTime.compactZeros
    (h : ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c)
    (ks : SizeTime x k) (layout : LayoutTime x s d)
    (caps : WordTime x (fun i => marks (cap i)))
    (low : ∀ i, 3 * panelLength (s i) (d i) ≤ cap i + 1)
    (high : ∀ i, cap i + 1 + (4 * panelLength (s i) (d i) - s i) * m i ≤
      Fintype.card (K i) + panelLength (s i) (d i)) :
    ∃ Z : ∀ i, Finset (K i), TestTime x k (fun i a => a ∈ Z i) ∧
      (∀ i, Disjoint (c i).kept (Z i)) ∧
      ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1 := by
  refine (h.kept ks).selectZeros ks caps
    ((WordTime.fixed x (marks 3)).mul layout.panelLength) low ?_
  intro i
  rw [Compact.kept_size]
  have bound := high i
  omega

theorem RowTime.exactControls
    (r : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i)
    (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (hf : ∀ i, Fintype.card (F i) = 2 ^ m i)
    (hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i))
    (fit : ∀ i, 4 * panelLength (s i) (d i) ≤ Fintype.card (F i))
    (size : ∀ i, (T i).card = 2 * panelLength (s i) (d i))
    (site : ∀ i, (S i).site = Equiv.refl _)
    (transfer : ∀ i, (S i).TransferProperty (panelLength (s i) (d i))
      ((e i).reads ((e i).embed (big i) (space i)))) :
    ∃ c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hk i)
        ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (Compact.project (big i) (room i)),
      ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c := by
  refine r.independent (a := fun i => (e i).coord)
    (π := fun i => Compact.project (big i) (room i)) t.ops.size ops l.panelLength t.width
    (SizeTime.fin l.bound) l.tapSize num t.bits ?_ ?_ size ?_ hf hk _ ?_ transfer
  · simpa only [site, Equiv.refl_apply] using l.inputLocations
  · simpa only [site, Equiv.refl_apply] using l.tapPointLocations t.width big room
  · intro i
    rw [size i, ← hf i]
    have := fit i
    omega
  · intro i v j
    rw [site i]
    exact (e i).reads_input _ _ _

#print axioms ControlTime.compactCells
#print axioms ControlTime.compactListing
#print axioms ControlTime.compactZeros
#print axioms RowTime.exactControls

end Andreev.Bit
