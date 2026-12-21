import NetworkTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V W U : I → Type} {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}
  {g : ∀ i, Numbering (U i)}

theorem MapTime.sumDom {a : ∀ i, V i ⊕ W i → U i}
    (l : SizeTime x e) (r : SizeTime x f) (sz : SizeTime x g)
    (left : MapTime x e g (fun i v => a i (.inl v)))
    (right : MapTime x f g (fun i w => a i (.inr w))) :
    MapTime x (fun i => (e i).sum (f i)) g a := by
  refine MapTime.build _ (l.sum r) sz ?_
  intro J B _ y s u env hu
  refine hu.sumCases (l.pull s env) ?_ ?_
  · intro arg
    let T := (j : J) × {v // u j = Sum.inl v}
    let t : T → I := fun z => s z.1
    have old := env.reindex (fun z : T => z.1)
    refine ((left.pull t old).apply (sz.pull t old) arg).congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => marks ((g (t z)).rank (a (t z) w)).val) z.2.property.symm
  · intro arg
    let T := (j : J) × {v // u j = Sum.inr v}
    let t : T → I := fun z => s z.1
    have old := env.reindex (fun z : T => z.1)
    refine ((right.pull t old).apply (sz.pull t old) arg).congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => marks ((g (t z)).rank (a (t z) w)).val) z.2.property.symm

theorem TestTime.sumDom {a : ∀ i, V i ⊕ W i → Prop}
    (l : SizeTime x e) (r : SizeTime x f)
    (left : TestTime x e (fun i v => a i (.inl v)))
    (right : TestTime x f (fun i w => a i (.inr w))) :
    TestTime x (fun i => (e i).sum (f i)) a := by
  refine TestTime.build _ (l.sum r) ?_
  intro J B _ y s u env hu
  refine hu.sumCases (l.pull s env) ?_ ?_
  · intro arg
    let T := (j : J) × {v // u j = Sum.inl v}
    let t : T → I := fun z => s z.1
    have old := env.reindex (fun z : T => z.1)
    refine ((left.pull t old).apply arg).congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => [truthBit (a (t z) w)]) z.2.property.symm
  · intro arg
    let T := (j : J) × {v // u j = Sum.inr v}
    let t : T → I := fun z => s z.1
    have old := env.reindex (fun z : T => z.1)
    refine ((right.pull t old).apply arg).congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => [truthBit (a (t z) w)]) z.2.property.symm

#print axioms MapTime.sumDom
#print axioms TestTime.sumDom

end Andreev.Bit
