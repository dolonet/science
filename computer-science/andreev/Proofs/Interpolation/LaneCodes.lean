import LaneTime

namespace Andreev.Bit

def PortNetwork.retAt {d} (P : PortNetwork) (a : Lane d) :=
  P.ret a.h a.v a.index

def PortNetwork.sendAt {d} (P : PortNetwork) (a : Lane d) : Fin 4 :=
  if a.h < d then P.send a.h (a.v / 2) (decide (a.v % 2 = 1)) a.index else 0

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d : I → ℕ} {p : ∀ i, ForwardMatch (portWidth (d i))}

theorem MatchTime.retAt (g : MatchTime x p) (depth : WordTime x (fun i => marks (d i)))
    {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun _ => Numbering.fin 4) (fun i => (p i).network.retAt (a i)) := by
  have index : ValueTime x (fun i => Numbering.fin (portWidth (a i).h))
      (fun i => (a i).index) := pos.position g.size
  exact (g.pathReturn depth (pos.height g.size) (pos.path g.size)
    (fun i => (a i).level)).apply (WordTime.fixed x (marks 4)) index

theorem MatchTime.sendAt (g : MatchTime x p) (depth : WordTime x (fun i => marks (d i)))
    {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun _ => Numbering.fin 4) (fun i => (p i).network.sendAt (a i)) := by
  have height := pos.height g.size
  have path := pos.path g.size
  have two := WordTime.fixed x (marks 2)
  have parity := ((path.mod two).equal (WordTime.fixed x (marks 1))).toValue Numbering.bool
  have index : ValueTime x (fun i => Numbering.fin (portWidth (a i).h))
      (fun i => (a i).index) := pos.position g.size
  refine (height.lt depth).ofDecide.truthCases ?_ ?_
  · let J := {i // (a i).h < d i}
    let s : J → I := Subtype.val
    have env := WordTime.self (fun i => x (s i))
    have send := (g.pull s env).pathSend (depth.reindex s) (height.reindex s)
      ((path.div two).reindex s) (fun i => i.property) (parity.pull s env)
    refine (send.apply (WordTime.fixed _ (marks 4)) (index.pull s env)).congr (fun _ => rfl) ?_
    intro i
    simp only [PortNetwork.sendAt, if_pos i.property, s]
  · refine (WordTime.fixed _ (marks 0)).congr (fun _ => rfl) ?_
    intro i
    simp only [PortNetwork.sendAt, if_neg i.property]
    rfl

#print axioms PortNetwork.retAt
#print axioms PortNetwork.sendAt
#print axioms MatchTime.retAt
#print axioms MatchTime.sendAt

end Andreev.Bit
