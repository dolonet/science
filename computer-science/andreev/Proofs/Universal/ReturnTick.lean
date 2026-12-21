import ReadySignals

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d k : I → ℕ} {p : ∀ i, Panel (d i)} {v : ∀ i, Fin (s i) → Bool}
  {S R : ∀ i, Lane (d i) → Bool}

theorem ReadySignals.returnAt (t : ReadySignals x s d k p v S R)
    {a : ∀ i, Lane (d i)} (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (key : ∀ i, returnKey (d i) (a i).h (a i).j = k i) :
    WordTime x (fun i => [truthBit (R i (a i) = false)]) := by
  let width := t.input.layout.width
  have height := arg.height width
  have path := arg.path width
  have pos := arg.position width
  let leaf : I → Bool := fun i => (a i).h == 0
  have test : WordTime x (fun i => [leaf i]) := height.equal (WordTime.fixed x (marks 0))
  refine test.cases ?_ ?_
  · let f : {i // leaf i = true} → I := Subtype.val
    have hz (i : {i // leaf i = true}) : (a (f i)).h = 0 := by
      simpa [f, leaf] using i.property
    have vt (i : {i // leaf i = true}) : (a (f i)).v < 2 ^ (d (f i) - 0) := by
      simpa only [hz i] using (a (f i)).path
    let j (i : {i // leaf i = true}) : Fin (portWidth 0) :=
      ⟨(a (f i)).j, by simpa only [hz i] using (a (f i)).pos⟩
    have same (i : {i // leaf i = true}) :
        atLane (Nat.zero_le (d (f i))) (vt i) (j i) = a (f i) :=
      Lane.ext _ _ (hz i).symm rfl rfl
    have localSite := (t.pull f (WordTime.self (x ∘ f))).here (arg.reindex f)
    refine (localSite.leafRule vt (path.reindex f) (j := j) (pos.reindex f)).congr
      (fun _ => rfl) ?_
    intro i
    have hk : returnKey (d (f i)) 0 (j i).val = k (f i) := by
      simpa only [hz i] using key (f i)
    have rule := (t.wire (f i)).priorLeaf (p := p (f i)) (vt i) (j i) hk
    dsimp only at rule
    rw [same i] at rule
    exact congrArg (fun q : Prop => [truthBit q]) (propext rule)
  · let f : {i // leaf i = false} → I := Subtype.val
    let g (i : {i // leaf i = false}) := (a (f i)).h - 1
    have hg (i : {i // leaf i = false}) : g i + 1 = (a (f i)).h := by
      have hn : (a (f i)).h ≠ 0 := by simpa [f, leaf] using i.property
      dsimp [g]
      omega
    have ht (i : {i // leaf i = false}) : g i + 1 ≤ d (f i) :=
      (hg i).le.trans (a (f i)).level
    have vt (i : {i // leaf i = false}) : (a (f i)).v < 2 ^ (d (f i) - (g i + 1)) := by
      simpa only [hg i] using (a (f i)).path
    let j (i : {i // leaf i = false}) : Fin (portWidth (g i + 1)) :=
      ⟨(a (f i)).j, by simpa only [hg i] using (a (f i)).pos⟩
    have same (i : {i // leaf i = false}) :
        atLane (ht i) (vt i) (j i) = a (f i) :=
      Lane.ext _ _ (hg i) rfl rfl
    have gs : WordTime (x ∘ f) (fun i => marks (g i)) :=
      (height.reindex f).sub (WordTime.fixed (x ∘ f) (marks 1))
    have localSite := (t.pull f (WordTime.self (x ∘ f))).here (arg.reindex f)
    refine (localSite.nodeRule ht vt gs (path.reindex f) (j := j) (pos.reindex f)).congr
      (fun _ => rfl) ?_
    intro i
    have hk : returnKey (d (f i)) (g i + 1) (j i).val = k (f i) := by
      simpa only [hg i] using key (f i)
    have rule := (t.wire (f i)).priorNode (p := p (f i)) (ht i) (vt i) (j i) hk
    dsimp only at rule
    rw [same i] at rule
    exact congrArg (fun q : Prop => [truthBit q]) (propext rule)

#print axioms Andreev.Bit.ReadySignals.returnAt

end Andreev.Bit
