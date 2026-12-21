import GatePlan

namespace Andreev.Bit

variable {I : Type*} {X : Type} [Fintype X] {x : I → List X}
  {U V : I → Type} {d : ∀ i, Numbering (U i)} {e f : ∀ i, Numbering (V i)}

theorem MapTime.retagSumRight (h : MapTime x e f (fun _ v => v))
    (leftSize : SizeTime x d) (src : SizeTime x e) (dst : SizeTime x f) :
    MapTime x (fun i => (d i).sum (e i)) (fun i => (d i).sum (f i)) (fun _ w => w) := by
  refine MapTime.build _ (leftSize.sum src) (leftSize.sum dst) ?_
  intro J B _ y s u env hu
  refine hu.sumCases (leftSize.pull s env) ?_ ?_
  · intro arg
    let T := (j : J) × {a : U (s j) // u j = Sum.inl a}
    have left := ValueTime.inl (f := fun z : T => f (s z.1)) arg
    refine left.congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => marks (((d (s z.1)).sum (f (s z.1))).rank w).val)
      z.2.property.symm
  · intro arg
    let T := (j : J) × {a : V (s j) // u j = Sum.inr a}
    let t : T → I := fun z => s z.1
    have old := env.reindex (fun z : T => z.1)
    have retagged := (h.pull t old).apply (dst.pull t old) arg
    have right := ValueTime.inr (leftSize.pull t old) retagged
    refine right.congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => marks (((d (s z.1)).sum (f (s z.1))).rank w).val)
      z.2.property.symm

theorem MapTime.planWire {n : I → ℕ} (h : MapTime x e f (fun _ v => v))
    (input : WordTime x (fun i => marks (n i))) (src : SizeTime x e) (dst : SizeTime x f) :
    MapTime x (fun i => PlanWire.order (n i) (e i))
      (fun i => PlanWire.order (n i) (f i)) (fun _ w => w) := by
  have unitSize : SizeTime x (fun _ => Numbering.ofEquiv finOneEquiv) :=
    WordTime.fixed x _
  have inputSize : SizeTime x (fun i => Numbering.fin (n i)) := input
  exact (h.retagSumRight unitSize src dst).retagSumRight inputSize
    (unitSize.sum src) (unitSize.sum dst)

#print axioms MapTime.retagSumRight
#print axioms MapTime.planWire

end Andreev.Bit
