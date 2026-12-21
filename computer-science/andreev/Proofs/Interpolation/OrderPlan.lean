import SortTime
import WireOrder

namespace Andreev.Bit

variable {I : Type*} {A X : Type} [Fintype X] {x : I → List X}
  {V : I → Type} [∀ i, Fintype (V i)] {e : ∀ i, Numbering (V i)} {n : I → ℕ}
  {p : ∀ i, GatePlan A (n i) (V i)}

theorem PlanTime.ordered (h : PlanTime x e p) :
    PlanTime x (fun i => (e i).sorted (p i).key) p := by
  let f := fun i => (e i).sorted (p i).key
  have sz : SizeTime x f := h.size
  refine ⟨h.inputs, sz, h.sortedMap.apply sz h.out, ?_, ?_, ?_⟩
  · intro J B _ y s v env arg
    exact h.key J s v env ((h.unsort.pull s env).apply (h.size.pull s env) arg)
  · intro J B _ y s v env arg
    exact h.table J s v env ((h.unsort.pull s env).apply (h.size.pull s env) arg)
  · intro a
    have old := h.size.planWire h.inputs
    have new := sz.planWire h.inputs
    have changeWire := h.sortedMap.planWire h.inputs h.size sz
    refine MapTime.build _ sz new ?_
    intro J B _ y s v env arg
    have src := (h.unsort.pull s env).apply (h.size.pull s env) arg
    have wire := ((h.ports a).pull s env).apply (old.pull s env) src
    exact (changeWire.pull s env).apply (new.pull s env) wire

#print axioms PlanTime.ordered

end Andreev.Bit
