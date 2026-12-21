import SiteInputs
import TruthLoops

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Update an entry when its key is reached. The local rule is tested on
a proposed zero at this entry, so success means that its final value is false. -/
theorem WordTime.tick {key k : I → ℕ} {a : I → Bool}
    (ks : WordTime x (fun i => marks (k i))) (keys : WordTime x (fun i => marks (key i)))
    (old : WordTime x (fun i => [truthBit ((if key i < k i then a i else false) = true)]))
    (current : WordTime (fun i : {i // key i = k i} => x i.val)
      (fun i => [truthBit (a i.val = false)])) :
    WordTime x (fun i => [truthBit ((if key i < k i + 1 then a i else false) = true)]) := by
  refine (keys.equal ks).ofDecide.truthCases ?_ ?_
  · refine current.truthNot.congr (fun _ => rfl) ?_
    intro i
    simp [i.property]
  · refine (old.reindex Subtype.val).congr (fun _ => rfl) ?_
    intro i
    have e : key i.val < k i.val + 1 ↔ key i.val < k i.val := by
      have := i.property
      omega
    simp only [e]

variable {s d : I → ℕ}

theorem LayoutTime.signalSteps (t : LayoutTime x s d) :
    WordTime x (fun i => marks (lastSignal (d i) + 1)) := by
  have two := WordTime.fixed x (marks 2)
  have one := WordTime.fixed x (marks 1)
  exact (((t.width.add one).mul ((two.mul t.depth).add two)).add one)

theorem LayoutTime.blankStart (t : LayoutTime x s d) {S R : ∀ i, Lane (d i) → Bool} :
    TestTime x (fun i => laneNumber (d i)) (fun i a => priorS 0 (S i) a = true) ∧
    TestTime x (fun i => laneNumber (d i)) (fun i a => priorR 0 (R i) a = true) := by
  have lanes := t.depth.laneSizeTime t.width
  have empty : TestTime x (fun i => laneNumber (d i)) (fun _ _ => false = true) := by
    refine TestTime.build _ lanes ?_
    intro J B _ w f a _env _arg
    exact WordTime.fixed _ _
  simpa only [priorS, priorR, Nat.not_lt_zero, if_false] using And.intro empty empty

#print axioms WordTime.tick
#print axioms LayoutTime.signalSteps
#print axioms LayoutTime.blankStart

end Andreev.Bit
