import GatePlan

namespace Andreev.Bit

universe u

variable {I : Type u} {A X : Type} {x : I → List X}
  {V : I → Type} {e : ∀ i, Numbering (V i)} {n : I → ℕ}
  {p : ∀ i, GatePlan A (n i) (V i)}

/-- Queries use the given numbering, before sorting the vertices. -/
structure PlanTime (x : I → List X) (e : ∀ i, Numbering (V i))
    (p : ∀ i, GatePlan A (n i) (V i)) : Prop where
  inputs : WordTime x (fun i => marks (n i))
  size : SizeTime x e
  out : ValueTime x e (fun i => (p i).out)
  key : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
    (s : J → I) (v : ∀ j, V (s j)), WordTime y (fun j => x (s j)) →
      ValueTime y (fun j => e (s j)) v →
        WordTime y (fun j => marks ((p (s j)).key (v j)))
  table : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
    (s : J → I) (v : ∀ j, V (s j)), WordTime y (fun j => x (s j)) →
      ValueTime y (fun j => e (s j)) v →
        WordTime y (fun j => [(p (s j)).table (v j)])
  ports : ∀ a : A, MapTime x e (fun i => PlanWire.order (n i) (e i))
    (fun i v => (p i).ports v a)

variable [Fintype X]

theorem SizeTime.planWire (sz : SizeTime x e) (input : WordTime x (fun i => marks (n i))) :
    SizeTime x (fun i => PlanWire.order (n i) (e i)) :=
  SizeTime.sum (e := fun i => Numbering.fin (n i)) input
    (SizeTime.sum (e := fun _ => Numbering.ofEquiv finOneEquiv) (WordTime.fixed x _) sz)

theorem PlanTime.before (h : PlanTime x e p)
    {v : ∀ i, V i} (arg : ValueTime x e v) :
    TestTime x e (fun i a => BeforeKey (e i) (p i).key a (v i)) := by
  refine TestTime.build _ h.size ?_
  intro J B _ y s u env hu
  have hv := arg.pull s env
  have ka := h.key J s u env hu
  have kb := h.key J s (fun j => v (s j)) env hv
  exact (ka.lt kb).ofDecide.truthOr
    ((ka.equal kb).ofDecide.truthAnd (WordTime.lt hu hv).ofDecide)

#print axioms PlanTime
#print axioms SizeTime.planWire
#print axioms PlanTime.before

end Andreev.Bit
