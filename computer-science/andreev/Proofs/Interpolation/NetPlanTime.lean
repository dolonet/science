import NetCases
import NetReturnTime
import NetSourceTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, NetVertex (s i) (d i)}

theorem LayoutTime.wireTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^d i)
    (arg : ValueTime x (fun i => netNumber (s i) (d i)) a) (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => (netRule (big i) (a i)).wire p) :=
  t.netCases arg
    (fun i v => marks ((netWireNumber (s i) (d i)).rank ((netRule (big i) v).wire p)).val)
    (fun _ r _ v => (t.reindex r).returnWire v p)
    (fun _ r _ v => (t.reindex r).sourceWire v p)
    (fun _ r _ v => (t.reindex r).padWire (fun j => big (r j)) v p)

theorem LayoutTime.net (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^d i) :
    PlanTime x (fun i => netNumber (s i) (d i)) (fun i => netPlan (big i)) := by
  refine ⟨t.inputs,t.nodes,?_,?_,?_,?_⟩
  · have last : ValueTime x (fun i => Numbering.fin (s i+1)) (fun i => Fin.last (s i)) :=
      t.bound
    exact ValueTime.inr t.lanes (ValueTime.inr t.lanes last)
  · intro J B _ y r v env arg
    exact (t.pull r env).keyTime arg
  · intro J B _ y r v env arg
    exact (t.pull r env).tableTime (fun j => big (r j)) arg
  · intro p
    refine MapTime.build _ t.nodes (t.nodes.planWire t.inputs) ?_
    intro J B _ y r v env arg
    exact (t.pull r env).wireTime (fun j => big (r j)) arg p

#print axioms LayoutTime.wireTime
#print axioms LayoutTime.net

end Andreev.Bit
