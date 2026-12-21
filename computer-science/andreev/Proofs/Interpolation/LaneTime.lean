import NetworkDepth
import LaneFamily
import LaneRank

namespace Andreev.Bit

def laneNumber (d : ℕ) := Numbering.ofEquiv (laneEquiv d)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d : I → ℕ} {a : ∀ i, Lane (d i)}

theorem ValueTime.height (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (w : WordTime x (fun i => marks (portWidth (d i)))) :
    WordTime x (fun i => marks (a i).h) :=
  (WordTime.div ha w).congr (fun _ => rfl) (fun i => congrArg marks (a i).rank_height)

theorem ValueTime.path (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (w : WordTime x (fun i => marks (portWidth (d i)))) :
    WordTime x (fun i => marks (a i).v) :=
  ((WordTime.mod ha w).div (w.portBelow (ha.height w) (fun i => (a i).level))).congr
    (fun _ => rfl) (fun i => congrArg marks (a i).rank_path)

theorem ValueTime.position (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (w : WordTime x (fun i => marks (portWidth (d i)))) :
    WordTime x (fun i => marks (a i).j) :=
  ((WordTime.mod ha w).mod (w.portBelow (ha.height w) (fun i => (a i).level))).congr
    (fun _ => rfl) (fun i => congrArg marks (a i).rank_pos)

theorem ValueTime.lane (a : ∀ i, Lane (d i))
    (w : WordTime x (fun i => marks (portWidth (d i))))
    (h : WordTime x (fun i => marks (a i).h)) (v : WordTime x (fun i => marks (a i).v))
    (j : WordTime x (fun i => marks (a i).j)) :
    ValueTime x (fun i => laneNumber (d i)) a :=
  (h.mul w).add ((v.mul (w.portBelow h (fun i => (a i).level))).add j)

theorem ValueTime.child (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (w : WordTime x (fun i => marks (portWidth (d i)))) (l : ∀ i, 0 < (a i).h) (b : Bool) :
    ValueTime x (fun i => laneNumber (d i)) (fun i => (a i).child (l i) b) :=
  ValueTime.lane _ w ((ha.height w).sub (WordTime.fixed x (marks 1)))
    (((WordTime.fixed x (marks 2)).mul (ha.path w)).add (WordTime.fixed x (marks b.toNat)))
    ((ha.position w).div (WordTime.fixed x (marks 2)))

theorem ValueTime.parent (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (w : WordTime x (fun i => marks (portWidth (d i)))) (l : ∀ i, (a i).h < d i) (b : Bool) :
    ValueTime x (fun i => laneNumber (d i)) (fun i => (a i).parent (l i) b) :=
  ValueTime.lane _ w ((ha.height w).add (WordTime.fixed x (marks 1)))
    ((ha.path w).div (WordTime.fixed x (marks 2)))
    (((WordTime.fixed x (marks 2)).mul (ha.position w)).add (WordTime.fixed x (marks b.toNat)))

#print axioms laneNumber
#print axioms ValueTime.height
#print axioms ValueTime.path
#print axioms ValueTime.position
#print axioms ValueTime.lane
#print axioms ValueTime.child
#print axioms ValueTime.parent

end Andreev.Bit
