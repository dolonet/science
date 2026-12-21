import FrameTime
import AffineTransfer
import PanelBudget

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine

/-- The degree cutoff for the affine transfer on packed sites. -/
def panelLength (s d : ℕ) := 1050 * (2*s + 3*64*2^d)

theorem panelLength_cost (s d : ℕ) :
    panelLength s d = cost (Fintype.card Bool) (Fintype.card (PackPoint s d))
      (Fintype.card (PackSite d)) (Fintype.card ChildOffset) := by
  simp only [panelLength, cost, lengthBound, PackPoint, PackSite, ChildOffset,
    Fintype.card_bool, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem panelLength_pos (s d : ℕ) : 0 < panelLength s d := by
  unfold panelLength
  positivity

theorem panelLength_bound {s : ℕ} (hs : 2 ≤ s) :
    panelLength s (networkDepth s) ≤ 808500*s := by
  unfold panelLength
  have hw := network_small hs
  omega

theorem LayoutTime.panelLength {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {s d : I → ℕ} (t : LayoutTime x s d) :
    WordTime x (fun i => marks (Andreev.Bit.panelLength (s i) (d i))) :=
  (WordTime.fixed x (marks 1050)).mul
    (((WordTime.fixed x (marks 2)).mul t.bound).add
      ((WordTime.fixed x (marks (3*64))).mul t.blocks))

end Andreev.Bit

#print axioms Andreev.Bit.panelLength_cost
#print axioms Andreev.Bit.panelLength_pos
#print axioms Andreev.Bit.panelLength_bound
#print axioms Andreev.Bit.LayoutTime.panelLength
