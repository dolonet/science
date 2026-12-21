import ProgramSlot

namespace Andreev.Bit

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B} {s d : I → ℕ}

structure LayoutTime (x : I → List A) (s d : I → ℕ) : Prop where
  bound : WordTime x (fun i => marks (s i))
  depth : WordTime x (fun i => marks (d i))
  blocks : WordTime x (fun i => marks (2^(d i)))

theorem LayoutTime.pull (t : LayoutTime x s d) (r : J → I)
    (env : WordTime y (fun j => x (r j))) :
    LayoutTime y (fun j => s (r j)) (fun j => d (r j)) :=
  ⟨env.trans (t.bound.reindex r), env.trans (t.depth.reindex r), env.trans (t.blocks.reindex r)⟩

theorem LayoutTime.reindex (t : LayoutTime x s d) (r : J → I) :
    LayoutTime (fun j => x (r j)) (fun j => s (r j)) (fun j => d (r j)) :=
  ⟨t.bound.reindex r, t.depth.reindex r, t.blocks.reindex r⟩

variable [Fintype A]

theorem WordTime.layout (size : WordTime x (fun i => marks (s i))) (hs : ∀ i, 2 ≤ s i) :
    LayoutTime x s (fun i => networkDepth (s i)) :=
  let depth := size.networkDepthTime hs
  ⟨size,depth,(size.networkWidth hs).twoBelow depth (fun _ => le_rfl)⟩

theorem LayoutTime.width (t : LayoutTime x s d) :
    WordTime x (fun i => marks (portWidth (d i))) :=
  (WordTime.fixed x (marks 4)).mul t.blocks

theorem LayoutTime.lanes (t : LayoutTime x s d) : SizeTime x (fun i => laneNumber (d i)) :=
  t.depth.laneSizeTime t.width

private theorem bitSize : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _

private theorem bitValue (b : Bool) : ValueTime x (fun _ => Numbering.bool) (fun _ => b) :=
  WordTime.fixed x _

theorem LayoutTime.slots (t : LayoutTime x s d) :
    SizeTime x (fun i => programNumber (s i) (d i)) := by
  have ops : SizeTime x (fun i => Numbering.fin (2^d i)) := t.blocks
  have data : SizeTime x (fun i => Numbering.fin (s i)) := t.bound
  have p := t.lanes.prod bitSize
  exact p.sum (p.sum ((ops.prod (bitSize.prod bitSize)).sum data))

theorem LayoutTime.ret (_t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (b : Bool) :
    ValueTime x (fun i => programNumber (s i) (d i)) (fun i => .inl (a i,b)) :=
  (arg.pair (bitValue b) bitSize).inl

theorem LayoutTime.send (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (b : Bool) :
    ValueTime x (fun i => programNumber (s i) (d i)) (fun i => .inr (.inl (a i,b))) :=
  ValueTime.inr (t.lanes.prod bitSize) (arg.pair (bitValue b) bitSize).inl

theorem LayoutTime.op (t : LayoutTime x s d) {r : ∀ i, Fin (2^d i)}
    (arg : ValueTime x (fun i => Numbering.fin (2^d i)) r) (a b : Bool) :
    ValueTime x (fun i => programNumber (s i) (d i))
      (fun i => .inr (.inr (.inl (r i,a,b)))) := by
  have p := t.lanes.prod bitSize
  exact ValueTime.inr p (ValueTime.inr p
    (arg.pair ((bitValue a).pair (bitValue b) bitSize) (bitSize.prod bitSize)).inl)

theorem LayoutTime.pad (t : LayoutTime x s d) {j : ∀ i, Fin (s i)}
    (arg : ValueTime x (fun i => Numbering.fin (s i)) j) :
    ValueTime x (fun i => programNumber (s i) (d i)) (fun i => .inr (.inr (.inr (j i)))) := by
  have p := t.lanes.prod bitSize
  have ops : SizeTime x (fun i => Numbering.fin (2^d i)) := t.blocks
  exact ValueTime.inr p (ValueTime.inr p
    (ValueTime.inr (ops.prod (bitSize.prod bitSize)) arg))

#print axioms LayoutTime.pull
#print axioms WordTime.layout
#print axioms LayoutTime.width
#print axioms LayoutTime.lanes
#print axioms LayoutTime.slots
#print axioms LayoutTime.ret
#print axioms LayoutTime.send
#print axioms LayoutTime.op
#print axioms LayoutTime.pad

end Andreev.Bit
