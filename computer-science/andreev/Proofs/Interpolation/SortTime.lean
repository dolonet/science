import SortPlan
import PlanTime

namespace Andreev.Bit

variable {I : Type*} {A X : Type} [Fintype X] {x : I → List X}
  {V : I → Type} [∀ i, Fintype (V i)] {e : ∀ i, Numbering (V i)} {n : I → ℕ}
  {p : ∀ i, GatePlan A (n i) (V i)}

theorem PlanTime.sortedMap (h : PlanTime x e p) :
    MapTime x e (fun i => (e i).sorted (p i).key) (fun _ v => v) := by
  classical
  refine MapTime.build _ h.size h.size ?_
  intro J B _ y s v env arg
  have g : PlanTime y (fun j => e (s j)) (fun j => p (s j)) := by
    refine ⟨env.trans (h.inputs.reindex s), h.size.pull s env, h.out.pull s env, ?_, ?_,
      fun a => (h.ports a).pull s env⟩
    · intro L D _ z t a old ha
      exact h.key L (s ∘ t) a (old.trans (env.reindex t)) ha
    · intro L D _ z t a old ha
      exact h.table L (s ∘ t) a (old.trans (env.reindex t)) ha
  have test := g.before arg
  refine WordTime.congr (test.sizeSubtype g.size) (fun _ => rfl) ?_
  intro j
  let pred := fun u => BeforeKey (e (s j)) (p (s j)).key u (v j)
  have size := Fintype.card_congr ((e (s j)).subtype pred).elem
  rw [Fintype.card_fin, Fintype.card_subtype] at size
  exact congrArg marks size

theorem PlanTime.unsort (h : PlanTime x e p) :
    MapTime x (fun i => (e i).sorted (p i).key) e (fun _ v => v) :=
  MapTime.inverse (fun i => Equiv.refl (V i)) h.sortedMap h.size h.size

#print axioms PlanTime.sortedMap
#print axioms PlanTime.unsort

end Andreev.Bit
