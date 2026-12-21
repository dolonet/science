import PanelAddress
import PanelRowsTime
import ControlAddress
import SelectZeros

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

theorem ControlTime.panelZeros
    (h : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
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
  rw [panel_kept_size]
  have bound := high i
  omega

end Andreev.Bit

#print axioms Andreev.Bit.ControlTime.panelZeros
