import MatchWord

namespace Andreev.Bit

variable {d h : ℕ} (p : ForwardMatch (portWidth d))

theorem ForwardMatch.branchStep (v r : ℕ) (lt : h + r < d) :
    p.atPath (h+r) (v / 2^r) =
      (p.atPath (h+(r+1)) (v / 2^(r+1))).child
        (decide (v / 2^r % 2 = 1)) (portWidth (h+r)) := by
  rw [atPath, if_pos lt, Nat.div_div_eq_div_mul, pow_succ, Nat.add_assoc]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

theorem WordTime.pathBit {v r : I → ℕ} (hv : WordTime x (fun i => marks (v i)))
    (pow : WordTime x (fun i => marks (2^(r i)))) :
    ValueTime x (fun _ => Numbering.bool) (fun i => decide (v i / 2^(r i) % 2 = 1)) :=
  (((hv.div pow).mod (WordTime.fixed x (marks 2))).equal
    (WordTime.fixed x (marks 1))).toValue Numbering.bool

#print axioms ForwardMatch.branchStep
#print axioms WordTime.pathBit

end Andreev.Bit
