import WatchGraph

namespace Andreev.Bit

open Andreev.Network Polynomial

private def watchColor {V E D : Type} [DecidableEq V] (H : Graph V E D)
    (w : V) (left right : Bool) : ZMod 3 :=
  if w = H.src H.anchor then 0 else
  if w = H.dst H.anchor then 1 else
  if left then (if right then 2 else 1) else 0

private theorem color_eq_two (c : ZMod 3) (h0 : c ≠ 0) (h1 : c ≠ 1) : c = 2 := by
  obtain ⟨j, rfl⟩ := (primeIndex 3).surjective c
  fin_cases j <;> first | contradiction | rfl

private theorem watchColor_hit {V E D : Type} [DecidableEq V] (H : Graph V E D)
    (f : {f // (watchGraph H).Passes f}) (w : V) :
    watchColor H w
      ((watchGraph H).hit f.val (.inr (.inr (.inl w))))
      ((watchGraph H).hit f.val (.inr (.inr (.inr w)))) = f.val w := by
  have zero : f.val (H.src H.anchor) = 0 := f.property.1
  have one : f.val (H.dst H.anchor) = 1 := f.property.2.1
  by_cases left : w = H.src H.anchor
  · simp [watchColor, left, zero]
  by_cases right : w = H.dst H.anchor
  · rw [watchColor, if_neg left, if_pos right, right, one]
  have hleft : (watchGraph H).hit f.val (.inr (.inr (.inl w))) = decide (f.val w ≠ 0) := by
    simp [Graph.hit, watchGraph, left, zero]
  have hright : (watchGraph H).hit f.val (.inr (.inr (.inr w))) = decide (f.val w ≠ 1) := by
    simp [Graph.hit, watchGraph, right, one]
  rw [hleft, hright]
  by_cases h0 : f.val w = 0
  · simp [watchColor, left, right, h0]
  by_cases h1 : f.val w = 1
  · simp [watchColor, left, right, h0, h1]
  · simpa [watchColor, left, right, h0, h1] using (color_eq_two _ h0 h1).symm

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  [∀ i, DecidableEq (V i)] {K : I → Type} [∀ i, Field (K i)]
  {z : ∀ i, Numbering (K i)} {k : I → ℕ}
  {r : ∀ i, GraphTable (watchGraph (H i)) (K i) (k i)}

/-- Read each color using the two comparison rows with the anchor endpoints. -/
theorem GraphTableTime.watchInverse
    (h : GraphTableTime x v (fun i => watchNum (v i) (e i)) z r)
    (g : GraphTime x v e d H) (size : SizeTime x z)
    (P : ∀ i, {P : (K i)[X] // P.natDegree ≤ k i ∧ ∀ a, P.eval a ∈ (r i).marked a})
    (value : MapTime x z z (fun i a => (P i).val.eval a)) :
    MapTime x v (fun _ => colorNum) (fun i => ((r i).encode.symm (P i)).val) := by
  have colors : SizeTime x (fun _ => colorNum) := WordTime.fixed x (marks 3)
  refine MapTime.build _ g.verts colors ?_
  intro J B _ y s w env arg
  let f (j : J) := (r (s j)).encode.symm (P (s j))
  have verts := g.verts.pull s env
  have edges := g.edges.pull s env
  have field := size.pull s env
  have anchor := g.anchor.pull s env
  have firstPin := (g.src.pull s env).apply verts anchor
  have secondPin := (g.dst.pull s env).apply verts anchor
  have read (row : ∀ j, Watch (V (s j)) (E (s j)))
      (rowTime : ValueTime y (fun j => watchNum (v (s j)) (e (s j))) row) :
      WordTime y (fun j => [(watchGraph (H (s j))).hit (f j).val (.inr (row j))]) := by
    have address := (h.address.pull s env).apply field rowTime
    have entry := (value.pull s env).apply field address
    refine ((h.bits.pull s env).apply (rowTime.pair entry field)).congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun b => [b])
    have reads := (r (s j)).reads (f j) (row j)
    rw [show (r (s j)).encode (f j) = P (s j) from (r (s j)).encode.apply_symm_apply _]
      at reads
    exact (Bool.eq_iff_iff.mpr (truthBit_iff _)).trans reads
  have left := read (fun j => .inr (.inl (w j))) (ValueTime.inr edges arg.inl)
  have right := read (fun j => .inr (.inr (w j))) (ValueTime.inr edges (ValueTime.inr verts arg))
  have fixed (c : ZMod 3) : ValueTime y (fun _ => colorNum) (fun _ => c) :=
    WordTime.fixed y (marks (colorNum.rank c).val)
  refine (ValueTime.cond (arg.eq firstPin) (fixed 0)
    (ValueTime.cond (arg.eq secondPin) (fixed 1)
      (ValueTime.cond left (ValueTime.cond right (fixed 2) (fixed 1)) (fixed 0)))).congr
        (fun _ => rfl) ?_
  intro j
  apply congrArg (fun c => marks (colorNum.rank c).val)
  simpa only [truthBit_iff, watchColor] using watchColor_hit (H (s j)) (f j) (w j)

#print axioms Andreev.Bit.GraphTableTime.watchInverse

end Andreev.Bit
