import PanelLabelTime
import DirectIndex
import DirectTrace

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {s d r n : I → ℕ} {Z T : ∀ i, Finset (K i)}
  {Y : I → Type} [∀ i, Fintype (Y i)] {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i) ⊕ Fin (s i)) (T i)}

theorem RowTime.directLabel
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (base : FieldTime x f) (ops : FieldTime x k) (l : LayoutTime x s d)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (cut : ∀ i, r i + n i ≤ s i) (b : Bool) :
    MapTime x (fun i => Numbering.fin (n i)) k
      (fun i j => Andreev.Two.dataSymbol (S i) (Equiv.refl _) (.inl (rightSlot (cut i) j))
        (fun t : Bool => if t then 1 else 0) (Z i) b) := by
  have identity : MapTime x k k (fun i => Equiv.refl (K i)) := by
    refine MapTime.build _ ops.size ops.size ?_
    intro J B _ y reindex a _ ha
    exact ha
  have bit : ValueTime x f (fun _ => if b then 1 else 0) := by
    cases b
    · exact base.zero
    · exact base.one
  have sizes := SizeTime.fin l.bound
  have slots := right_slot_time rs ns sizes cut
  refine MapTime.build _ (SizeTime.fin ns) ops.size ?_
  intro J B _ y reindex j env hj
  have slot := (slots.pull reindex env).apply (sizes.pull reindex env) hj
  exact (rows.pull reindex env).dataSymbol (base.pull reindex env) (ops.pull reindex env)
    (zeros.pull reindex env) (fun _ => Equiv.refl _) (identity.pull reindex env)
    (fun _ t => if t then 1 else 0) b (bit.pull reindex env) slot.inl

#print axioms Andreev.Bit.RowTime.directLabel

end Andreev.Bit
