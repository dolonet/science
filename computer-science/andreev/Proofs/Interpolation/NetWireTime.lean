import UniversalPlan
import CompileBitsTime

namespace Andreev.Bit

def netWireNumber (s d : ℕ) := PlanWire.order (programSize s d + s) (netNumber s d)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

theorem LayoutTime.nodes (t : LayoutTime x s d) :
    SizeTime x (fun i => netNumber (s i) (d i)) :=
  t.lanes.sum (t.lanes.sum (SizeTime.fin (t.bound.add (WordTime.fixed x (marks 1)))))

theorem LayoutTime.inputs (t : LayoutTime x s d) :
    WordTime x (fun i => marks (programSize (s i) (d i) + s i)) :=
  WordTime.add t.slots t.bound

theorem LayoutTime.off (t : LayoutTime x s d) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun _ => offWire) := by
  refine ValueTime.inr (SizeTime.fin t.inputs) (ValueTime.inl ?_)
  exact WordTime.fixed x _

theorem LayoutTime.cfg (_t : LayoutTime x s d) {u : ∀ i, ProgramSlot (s i) (d i)}
    (arg : ValueTime x (fun i => programNumber (s i) (d i)) u) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => cfgWire (u i)) := by
  exact ValueTime.inl (e := fun i => Numbering.fin (programSize (s i) (d i)+s i))
    (v := fun i => Fin.castAdd (s i) (slot (s i) (d i) (u i))) arg

theorem LayoutTime.datum (t : LayoutTime x s d) {j : ∀ i, Fin (s i)}
    (arg : ValueTime x (fun i => Numbering.fin (s i)) j) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => datumWire (j i)) := by
  exact ValueTime.inl (e := fun i => Numbering.fin (programSize (s i) (d i)+s i))
    (v := fun i => Fin.natAdd (programSize (s i) (d i)) (j i)) (WordTime.add t.slots arg)

theorem LayoutTime.vertex (t : LayoutTime x s d) {v : ∀ i, NetVertex (s i) (d i)}
    (arg : ValueTime x (fun i => netNumber (s i) (d i)) v) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => .inr (.inr (v i))) :=
  ValueTime.inr (SizeTime.fin t.inputs)
    (ValueTime.inr (e := fun _ => Numbering.ofEquiv finOneEquiv) (WordTime.fixed x _) arg)

theorem LayoutTime.retWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => retWire (a i)) :=
  t.vertex arg.inl

theorem LayoutTime.srcWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => srcWire (a i)) :=
  t.vertex (ValueTime.inr t.lanes arg.inl)

theorem LayoutTime.accWireTime (t : LayoutTime x s d) {j : ∀ i, Fin (s i+1)}
    (arg : ValueTime x (fun i => Numbering.fin (s i+1)) j) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => accWire (j i)) :=
  t.vertex (ValueTime.inr t.lanes (ValueTime.inr t.lanes arg))

theorem LayoutTime.root (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (arg : WordTime x (fun i => marks (j i).val)) :
    ValueTime x (fun i => laneNumber (d i)) (fun i => Lane.root (j i)) :=
  ValueTime.lane _ t.width t.depth (WordTime.fixed x (marks 0)) arg

#print axioms LayoutTime.nodes
#print axioms LayoutTime.inputs
#print axioms LayoutTime.off
#print axioms LayoutTime.cfg
#print axioms LayoutTime.datum
#print axioms LayoutTime.vertex
#print axioms LayoutTime.retWireTime
#print axioms LayoutTime.srcWireTime
#print axioms LayoutTime.accWireTime
#print axioms LayoutTime.root

end Andreev.Bit
