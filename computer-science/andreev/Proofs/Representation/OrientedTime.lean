import InputPlacement
import CopyColors
import FieldInverse
import PaintTime
import TruthTime

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- The size and operation tables of the fixed color field are constant words. -/
theorem colorTimeField : FieldTime x (fun _ => colorNum) :=
  ⟨WordTime.fixed x _, WordTime.fixed x _, WordTime.fixed x _⟩

variable {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

/-- Read the anchor orientation by comparing the left copy with the source vertex. -/
theorem PlacementTime.pinDifference [∀ i, DecidableEq (V i)]
    (h : PlacementTime x v e z p) (g : GraphTime x v e d H) :
    ValueTime x (fun _ => colorNum) (fun i => (p i).copy.pinR - (p i).copy.pinL) := by
  have anchor := h.place.apply h.size g.anchor
  have left := h.left.proj.apply h.left.size anchor
  have owner := h.owner.apply g.verts (left.inl (f := fun i => (p i).z))
  have src := g.src.apply g.verts g.anchor
  refine (owner.eq src).truthCases ?_ ?_
  · refine (WordTime.fixed _ (marks (colorNum.rank (1 - 0)).val)).congr (fun _ => rfl) ?_
    intro i
    have hi := i.property
    change (p i.val).copy.owner (tail (p i.val).left.i (p i.val).Z
      ((p i.val).copy.place (H i.val).anchor)) = (H i.val).src (H i.val).anchor at hi
    simp only [CopyMap.pinR, CopyMap.pinL, if_pos hi]
  · refine (WordTime.fixed _ (marks (colorNum.rank (0 - 1)).val)).congr (fun _ => rfl) ?_
    intro i
    have hi := i.property
    change (p i.val).copy.owner (tail (p i.val).left.i (p i.val).Z
      ((p i.val).copy.place (H i.val).anchor)) ≠ (H i.val).src (H i.val).anchor at hi
    simp only [CopyMap.pinR, CopyMap.pinL, if_neg hi]

/-- At each comparison use the right color minus the left color. -/
theorem PlacementTime.differences (h : PlacementTime x v e z p) (g : GraphTime x v e d H)
    {f : ∀ i, V i → ZMod 3} (colors : MapTime x v (fun _ => colorNum) f) :
    MapTime x (fun i => (p i).t) (fun _ => colorNum)
      (fun i t => f i ((p i).copy.owner (.inr ((p i).right.i t))) -
        f i ((p i).copy.owner (.inl ((p i).left.i t)))) := by
  refine MapTime.build _ h.size colorTimeField.size ?_
  intro J B _ y s t env ht
  have verts := g.verts.pull s env
  have leftSize := h.left.size.pull s env
  have rightSize := h.right.size.pull s env
  have left := (h.left.proj.pull s env).apply leftSize ht
  have right := (h.right.proj.pull s env).apply rightSize ht
  have owner := h.owner.pull s env
  have paint := colors.pull s env
  exact colorTimeField.sub
    (paint.apply colorTimeField.size (owner.apply verts (ValueTime.inr leftSize right)))
    (paint.apply colorTimeField.size (owner.apply verts (left.inl (f := fun j => (p (s j)).z))))

#print axioms colorTimeField
#print axioms PlacementTime.pinDifference
#print axioms PlacementTime.differences

end Andreev.Bit
