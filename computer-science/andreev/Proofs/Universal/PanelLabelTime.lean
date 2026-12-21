import PanelControls
import PanelTable
import DataSymbolTime
import RootSampleTime
import AddressSetTime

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

theorem RowTime.panelLabel
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (base : FieldTime x f) (ops : FieldTime x k) (l : LayoutTime x s d)
    (zeros : TestTime x k (fun i a => a ∈ Z i)) (b : Bool) :
    MapTime x (fun i => Numbering.fin (s i)) k
      (fun i j => Andreev.Two.dataSymbol (S i) squareRoot.toEquiv (.inl j)
        (fun b : Bool => if b then 1 else 0) (Z i) b) := by
  have root : MapTime x k k (fun i => (squareRoot : K i ≃ₗ[Bit] K i).toEquiv) := by
    refine MapTime.build _ ops.size ops.size ?_
    intro J B _ y r a env ha
    exact (ops.pull r env).squareRoot ha
  have bit : ValueTime x f (fun _ => if b then 1 else 0) := by
    cases b
    · exact base.zero
    · exact base.one
  refine MapTime.build _ (SizeTime.fin l.bound) ops.size ?_
  intro J B _ y r j env hj
  exact (rows.pull r env).dataSymbol (base.pull r env) (ops.pull r env)
    (zeros.pull r env) (fun _ => squareRoot.toEquiv) (root.pull r env)
    (fun _ b => if b then 1 else 0) b (bit.pull r env) hj.inl

theorem RowTime.panelAddress
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ks : SizeTime x k) (l : LayoutTime x s d) :
    MapTime x (fun i => Numbering.fin (s i)) k (fun i => Andreev.Bit.panelAddress (S i)) := by
  refine MapTime.build _ (SizeTime.fin l.bound) ks ?_
  intro J B _ y r j env hj
  exact ((rows.siteAddress ks).pull r env).apply (ks.pull r env) hj.inl

#print axioms Andreev.Bit.RowTime.panelLabel
#print axioms Andreev.Bit.RowTime.panelAddress

end Andreev.Bit
