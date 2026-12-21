import NetWireTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, Lane (d i)}

private theorem netStride (t : LayoutTime x s d) :
    WordTime x (fun i => marks (2*d i + 2)) :=
  ((WordTime.fixed x (marks 2)).mul t.depth).add (WordTime.fixed x (marks 2))

theorem LayoutTime.returnKeyTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    WordTime x (fun i => marks (returnKey (d i) (a i).h (a i).j)) := by
  have height := arg.height t.width
  have factor := t.width.twoBelow (t.depth.sub height) (fun _ => Nat.sub_le _ _)
  exact ((factor.mul (arg.position t.width)).mul (netStride t)).add
    ((t.depth.add (WordTime.fixed x (marks 1))).add height)

theorem LayoutTime.sourceKeyTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    WordTime x (fun i => marks (sourceKey (d i) (a i).h (a i).j)) := by
  have level := t.depth.sub (arg.height t.width)
  have factor := t.width.twoBelow level (fun _ => Nat.sub_le _ _)
  exact ((factor.mul ((arg.position t.width).add (WordTime.fixed x (marks 1)))).mul
    (netStride t)).add level

theorem LayoutTime.accKeyTime (t : LayoutTime x s d) {j : ∀ i, Fin (s i + 1)}
    (arg : ValueTime x (fun i => Numbering.fin (s i + 1)) j) :
    WordTime x (fun i => marks (lastSignal (d i) + 1 + (j i).val)) :=
  (((t.width.add (WordTime.fixed x (marks 1))).mul (netStride t)).add
    (WordTime.fixed x (marks 1))).add arg

theorem LayoutTime.sourceTable (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    WordTime x (fun i => [(netSource (s i) (a i)).table]) := by
  refine ((arg.height t.width).lt t.depth).ofDecide.truthCases ?_ ?_
  · let f := fun u : Fin 6 → Bool =>
      let c := readCode (u 0) (u 1)
      if c = 1 then u 2 else if c = 2 then u 3 else false
    refine (WordTime.fixed _ [f]).congr (fun _ => rfl) ?_
    intro i
    rw [netSource,dif_pos i.property]
    rfl
  · have j := arg.position t.width
    have four := WordTime.fixed x (marks 4)
    have test := (t.bound.le (j.div four)).ofDecide.truthAnd
      ((j.mod four).equal (WordTime.fixed x (marks 2))).ofDecide
    refine (test.reindex Subtype.val).truthCases ?_ ?_
    · let f := fun b : Fin 6 → Bool =>
        b (if b 0 then (if b 1 then 5 else 4) else (if b 1 then 3 else 2))
      refine (WordTime.fixed _ [f]).congr (fun _ => rfl) ?_
      intro i
      rw [netSource,dif_neg i.val.property]
      apply congrArg (fun t => [t])
      funext b
      simp only [netRoot,netRootTable,Lane.top,if_pos i.property]
      rfl
    · refine (WordTime.fixed _ [fun b : Fin 6 → Bool => b 0]).congr (fun _ => rfl) ?_
      intro i
      rw [netSource,dif_neg i.val.property]
      apply congrArg (fun t => [t])
      funext b
      simp only [netRoot,netRootTable,Lane.top,if_neg i.property]

#print axioms LayoutTime.returnKeyTime
#print axioms LayoutTime.sourceKeyTime
#print axioms LayoutTime.accKeyTime
#print axioms LayoutTime.sourceTable

end Andreev.Bit
