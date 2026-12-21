import NetWireTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

private theorem wireTime_congr {u v : ∀ i, NetWire (s i) (d i)}
    (time : ValueTime x (fun i => netWireNumber (s i) (d i)) u)
    (eq : ∀ i, u i = v i) : ValueTime x (fun i => netWireNumber (s i) (d i)) v :=
  time.congr (fun _ => rfl) (fun i => by rw [eq i])

private theorem rootOpWireTime (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (pos : WordTime x (fun i => marks (j i).val)) (h : ∀ i, (j i).val % 4 = 2)
    (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => netRootOpWire (j i) (h i) p) := by
  have block := pos.div (WordTime.fixed x (marks 4))
  by_cases hp : p.val < 2
  · let r (i : I) : Fin (portWidth (d i)) :=
      ⟨4 * ((j i).val / 4) + p.val, by
        have hj := (j i).isLt
        have hr := h i
        omega⟩
    have rTime : WordTime x (fun i => marks (r i).val) :=
      ((WordTime.fixed x (marks 4)).mul block).add (WordTime.fixed x (marks p.val))
    exact wireTime_congr (t.retWireTime (t.root r rTime))
      (fun i => by simp only [netRootOpWire, dif_pos hp, r])
  · let r (i : I) : Fin (2 ^ d i) :=
      ⟨(j i).val / 4, by
        have hj := (j i).isLt
        unfold portWidth at hj
        omega⟩
    exact wireTime_congr
      (t.cfg (t.op (r := r) block (decide (4 ≤ p.val)) (decide (p.val % 2 = 1))))
      (fun i => by simp only [netRootOpWire, dif_neg hp, r])

private theorem rootWireTime (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (pos : WordTime x (fun i => marks (j i).val)) (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => netRootWire (s i) (j i) p) := by
  have four := WordTime.fixed x (marks 4)
  have block := pos.div four
  have rem := pos.mod four
  refine (block.lt t.bound).ofDecide.truthCases ?_ ?_
  · let J := {i // (j i).val / 4 < s i}
    let f : J → I := Subtype.val
    by_cases hp : p.val = 0
    · have test := (rem.equal (WordTime.fixed x (marks 0))).ofDecide.reindex f
      refine test.truthCases ?_ ?_
      · let r (i : {i : J // (j (f i)).val % 4 = 0}) : Fin (s (f i.val)) :=
          ⟨(j (f i.val)).val / 4, i.val.property⟩
        let g := f ∘ (Subtype.val : {i : J // (j (f i)).val % 4 = 0} → J)
        refine wireTime_congr ((t.reindex g).datum (j := r) (block.reindex g)) ?_
        intro i
        simp only [netRootWire, dif_pos i.val.property, i.property, hp, and_self, if_pos, r, g, f,
          Function.comp_apply]
      · refine wireTime_congr ((t.reindex (f ∘ Subtype.val)).off) ?_
        intro i
        have hn : ¬ ((j (f i.val)).val % 4 = 0 ∧ p.val = 0) := fun h => i.property h.1
        simp only [netRootWire, dif_pos i.val.property, if_neg hn]
    · refine wireTime_congr ((t.reindex f).off) ?_
      intro i
      have hn : ¬ ((j (f i)).val % 4 = 0 ∧ p.val = 0) := fun h => hp h.2
      simp only [netRootWire, dif_pos i.property, if_neg hn]
  · let J := {i // ¬ ((j i).val / 4 < s i)}
    let f : J → I := Subtype.val
    have test := (rem.lt (WordTime.fixed x (marks 2))).ofDecide.reindex f
    refine test.truthCases ?_ ?_
    · let g := f ∘ (Subtype.val : {i : J // (j (f i)).val % 4 < 2} → J)
      by_cases hp : p.val = 0
      · refine wireTime_congr
          ((t.reindex g).retWireTime ((t.reindex g).root _ (pos.reindex g))) ?_
        intro i
        simp only [netRootWire, dif_neg i.val.property, if_pos i.property, if_pos hp]
        rfl
      · refine wireTime_congr ((t.reindex g).off) ?_
        intro i
        simp only [netRootWire, dif_neg i.val.property, if_pos i.property, if_neg hp]
    · let K := {i : J // ¬ ((j (f i)).val % 4 < 2)}
      let g : K → I := f ∘ Subtype.val
      have test := (rem.equal (WordTime.fixed x (marks 2))).ofDecide.reindex g
      refine test.truthCases ?_ ?_
      · let r := g ∘ (Subtype.val : {i : K // (j (g i)).val % 4 = 2} → K)
        refine wireTime_congr
          (rootOpWireTime (t.reindex r) (fun i => j (r i)) (pos.reindex r)
            (fun i => i.property) p) ?_
        intro i
        have h : (j i.val.val.val).val % 4 = 2 := i.property
        simp only [netRootWire, dif_neg i.val.val.property, if_neg i.val.property, dif_pos h]
        rfl
      · refine wireTime_congr ((t.reindex (g ∘ Subtype.val)).off) ?_
        intro i
        have h : ¬ (j i.val.val.val).val % 4 = 2 := i.property
        simp only [netRootWire, dif_neg i.val.val.property, if_neg i.val.property, dif_neg h]

private theorem sendWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (h : ∀ i, (a i).h < d i) (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => (netSend (s i) (a i) (h i)).wire p) := by
  fin_cases p
  · exact t.cfg (t.send arg false)
  · exact t.cfg (t.send arg true)
  · exact t.srcWireTime (arg.parent t.width h false)
  · exact t.srcWireTime (arg.parent t.width h true)
  · exact t.off
  · exact t.off

/-- Compute the wire number at any fixed port of a network source. -/
theorem LayoutTime.sourceWire (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i)) (fun i => (netSource (s i) (a i)).wire p) := by
  refine ((arg.height t.width).lt t.depth).ofDecide.truthCases ?_ ?_
  · let f : {i // (a i).h < d i} → I := Subtype.val
    refine wireTime_congr (sendWireTime (t.reindex f) (arg.reindex f) (fun i => i.property) p) ?_
    intro i
    simp only [netSource, dif_pos i.property]
  · let f : {i // ¬ ((a i).h < d i)} → I := Subtype.val
    refine wireTime_congr
      (rootWireTime (t.reindex f) (fun i => (a (f i)).top) ((arg.position t.width).reindex f) p) ?_
    intro i
    simp only [netSource, dif_neg i.property, netRoot]

#print axioms LayoutTime.sourceWire

end Andreev.Bit
