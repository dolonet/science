import PacketSets
import OrbitContribution

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}

variable [Fintype A] [∀ i, DecidableEq (K i)] (h : PacketClock x v f k b g)

theorem PacketClock.weight {z : ∀ i, K i} {p : ∀ i, V i}
    (hz : ValueTime x k z) (hp : ValueTime x v p) :
    ValueTime x k (fun i => (g i).weight (z i) (p i)) := by
  let ops := h.field.ext
  have point := h.point.apply ops.size hp
  exact ops.div (ops.nodalValue h.front hz) (ops.sub hz point)

theorem PacketClock.backWeight {p : ∀ i, V i} {j : ∀ i, V i × V i}
    {l : ∀ i, Fin (r i)} (hp : ValueTime x v p)
    (hj : ValueTime x (fun i => (v i).prod (v i)) j)
    (hl : ValueTime x (fun i => Numbering.fin (r i)) l) :
    ValueTime x k (fun i => (b i).backWeight (p i) (j i) (l i)) := by
  let ops := h.field.ext
  have point := h.point.apply ops.size hp
  have node := h.nodes.apply ops.size (hj.pair hl (SizeTime.fin h.field.length))
  exact ops.div ops.one (ops.mul (ops.sub point node) (ops.nodalSlope h.back node))

theorem PacketClock.share {p : ∀ i, V i} {j : ∀ i, V i × V i} {y : ∀ i, K i}
    (hp : ValueTime x v p) (hj : ValueTime x (fun i => (v i).prod (v i)) j)
    (hy : ValueTime x k y) :
    ValueTime x k (fun i => (b i).share (p i) (j i) (y i)) := by
  refine h.field.ext.sum (SizeTime.fin h.field.length)
    (fun i l => (b i).backWeight (p i) (j i) l * (q i).step l.val (y i)) ?_
  intro J B _ w s l env hl
  have localClock := h.pull s env
  have tower := localClock.field
  apply tower.ext.mul (localClock.backWeight (hp.pull s env) (hj.pull s env) hl)
  simpa only [Extension.step_apply] using tower.iter (hy.pull s env) hl

#print axioms Andreev.Bit.PacketClock.weight
#print axioms Andreev.Bit.PacketClock.backWeight
#print axioms Andreev.Bit.PacketClock.share

end Andreev.Bit
