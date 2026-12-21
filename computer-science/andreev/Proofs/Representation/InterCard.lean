import SumOverNum

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} [∀ i, DecidableEq (V i)] {e : ∀ i, Numbering (V i)}
  {R : ∀ i, V i → Finset (V i)} {a b : ∀ i, V i}

theorem TestTime.interCard (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e)
    (ha : ValueTime x e a) (hb : ValueTime x e b) :
    WordTime x (fun i => marks (R i (a i) ∩ R i (b i)).card) := by
  refine TestTime.cardSet (S := fun i => R i (a i) ∩ R i (b i)) ?_ n
  refine TestTime.build _ n ?_
  intro J B _ y s t env val
  have table := h.pull s env
  have yes := table.apply ((ha.pull s env).pair val (n.pull s env))
  have ok := table.apply ((hb.pull s env).pair val (n.pull s env))
  refine (yes.truthAnd ok).congr (fun _ => rfl) ?_
  intro j
  simp only [Finset.mem_inter]

#print axioms TestTime.interCard

end Andreev.Bit
