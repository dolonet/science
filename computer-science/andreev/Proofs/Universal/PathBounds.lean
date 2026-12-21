import SiteTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

theorem LayoutTime.portCount (t : LayoutTime x s d) {h : I → ℕ}
    (ht : ∀ i, h i ≤ d i) (hs : WordTime x (fun i => marks (h i))) :
    WordTime x (fun i => marks (portWidth (h i))) :=
  t.width.portBelow hs ht

theorem LayoutTime.pathCount (t : LayoutTime x s d) {h : I → ℕ}
    (ht : ∀ i, h i ≤ d i) (hs : WordTime x (fun i => marks (h i))) :
    WordTime x (fun i => marks (2^(d i - h i))) := by
  refine (t.width.div (t.portCount ht hs)).congr (fun _ => rfl) (fun i => congrArg marks ?_)
  rw [← path_width (ht i), Nat.mul_div_cancel _ (portWidth_pos (h i))]

theorem LayoutTime.atPort (t : LayoutTime x s d) {h v : I → ℕ}
    (ht : ∀ i, h i ≤ d i) (vt : ∀ i, v i < 2^(d i - h i))
    (hs : WordTime x (fun i => marks (h i))) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ i, Fin (portWidth (h i))}
    (js : ValueTime x (fun i => Numbering.fin (portWidth (h i))) j) :
    ValueTime x (fun i => laneNumber (d i)) (fun i => atLane (ht i) (vt i) (j i)) :=
  ValueTime.lane _ t.width hs vs js

theorem LayoutTime.parentPort (t : LayoutTime x s d) {h v : I → ℕ}
    (ht : ∀ i, h i+1 ≤ d i) (vt : ∀ i, v i < 2^(d i - (h i+1)))
    (hs : WordTime x (fun i => marks (h i))) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ i, Fin (portWidth (h i))}
    (js : ValueTime x (fun i => Numbering.fin (portWidth (h i))) j) (b : Bool) :
    ValueTime x (fun i => laneNumber (d i))
      (fun i => Andreev.Bit.parentPort (ht i) (vt i) b (j i)) :=
  ValueTime.lane _ t.width (hs.add (WordTime.fixed x (marks 1))) vs
    (((WordTime.fixed x (marks 2)).mul js).add (WordTime.fixed x (marks b.toNat)))

theorem LayoutTime.childPort (t : LayoutTime x s d) {h v : I → ℕ}
    (ht : ∀ i, h i+1 ≤ d i) (vt : ∀ i, v i < 2^(d i - (h i+1)))
    (hs : WordTime x (fun i => marks (h i))) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ i, Fin (portWidth (h i))}
    (js : ValueTime x (fun i => Numbering.fin (portWidth (h i))) j) (b : Bool) :
    ValueTime x (fun i => laneNumber (d i))
      (fun i => Andreev.Bit.childPort (ht i) (vt i) b (j i)) :=
  t.atPort (fun i => Nat.le_of_succ_le (ht i)) (fun i => portPath_valid (ht i) (vt i) b) hs
    (((WordTime.fixed x (marks 2)).mul vs).add (WordTime.fixed x (marks b.toNat))) js

#print axioms Andreev.Bit.LayoutTime.pathCount
#print axioms Andreev.Bit.LayoutTime.portCount
#print axioms Andreev.Bit.LayoutTime.atPort
#print axioms Andreev.Bit.LayoutTime.parentPort
#print axioms Andreev.Bit.LayoutTime.childPort

end Andreev.Bit
