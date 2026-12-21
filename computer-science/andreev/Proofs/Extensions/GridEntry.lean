import GridCellTime
import TimedGrid

namespace Andreev.Bit

open DG285.Grid DG285.Plane

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} {f : ∀ i, Numbering (F i)} {n s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {c : ∀ i, Circuit (n i) (s i)} {a b l v : ∀ i, F i}

theorem SchemeTime.gridEntry (h : SchemeTime x f u) (base : SizeTime x f)
    (g : GridCircuitTime x c)
    (ha : ValueTime x f a) (hb : ValueTime x f b) (hl : ValueTime x f l) (hv : ValueTime x f v) :
    WordTime x (fun i => [truthBit (
      (∀ j, a i = (u i).A j → ∃ w, l i = (u i).bit w) ∧
      (∀ j, b i = (u i).B j → ∃ r, Legal ((c i).node j) r ∧ v i = (u i).enc r))]) := by
  letI : Finite Record := Finite.of_injective _ recordEquiv.injective
  have count := SizeTime.fin h.size
  have bit := WordTime.anyFixed (p := fun i w => l i = (u i).bit w) (fun w => hl.eq (h.bit w))
  have rows : TestTime x (fun i => Numbering.fin (s i))
      (fun i j => a i = (u i).A j → ∃ w, l i = (u i).bit w) := by
    refine TestTime.build _ count ?_
    intro J B _ y reindex j env hj
    have address := (h.left.pull reindex env).apply (base.pull reindex env) hj
    exact ((ha.pull reindex env).eq address).truthImplies (env.trans (bit.reindex reindex))
  have columns : TestTime x (fun i => Numbering.fin (s i))
      (fun i j => b i = (u i).B j → ∃ r, Legal ((c i).node j) r ∧ v i = (u i).enc r) := by
    refine TestTime.build _ count ?_
    intro J B _ y reindex j env hj
    have hc := g.pull reindex env
    have address := (h.right.pull reindex env).apply (base.pull reindex env) hj
    apply ((hb.pull reindex env).eq address).truthImplies
    apply WordTime.anyFixed
    intro r
    exact (grid_legal_time hc.word hj r).truthAnd
      ((hv.pull reindex env).eq ((h.record r).pull reindex env))
  exact (rows.all count).truthAnd (columns.all count)

#print axioms Andreev.Bit.SchemeTime.gridEntry

end Andreev.Bit
