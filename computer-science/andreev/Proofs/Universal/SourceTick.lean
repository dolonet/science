import ReadySignals

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d k : I → ℕ} {p : ∀ i, Panel (d i)} {v : ∀ i, Fin (s i) → Bool}
  {S R : ∀ i, Lane (d i) → Bool} {a : ∀ i, Lane (d i)}

private theorem ReadySignals.sourceAtRoot (t : ReadySignals x s d k p v S R)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (key : ∀ i, sourceKey (d i) (a i).h (a i).j = k i)
    (root : ∀ i, (a i).h = d i) :
    WordTime x (fun i => [truthBit (S i (a i) = false)]) := by
  let j (i : I) : Fin (portWidth (d i)) := ⟨(a i).j, by
    have pos := (a i).pos
    rwa [root i] at pos⟩
  have js : ValueTime x (fun i => Numbering.fin (portWidth (d i))) j :=
    arg.position t.input.layout.width
  have atRoot (i : I) : a i = Lane.root (j i) := by
    have path := (a i).path
    rw [root i] at path
    simp at path
    exact Lane.ext _ _ (root i) path rfl
  refine ((t.here (t.input.layout.root j js)).rootRule js).congr (fun _ => rfl) ?_
  intro i
  have hk : sourceKey (d i) (d i) (j i).val = k i := by
    simpa only [root i] using key i
  rw [propext ((t.wire i).priorRoot (t.input.big i) (j i) hk)]
  exact congrArg (fun lane => [truthBit (S i lane = false)]) (atRoot i).symm

private theorem ReadySignals.sourceAtChild (t : ReadySignals x s d k p v S R)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (key : ∀ i, sourceKey (d i) (a i).h (a i).j = k i)
    (lt : ∀ i, (a i).h < d i) (b : Bool)
    (side : ∀ i, decide ((a i).v % 2 = 1) = b) :
    WordTime x (fun i => [truthBit (S i (a i) = false)]) := by
  let layout := t.input.layout
  let ht (i : I) : (a i).h + 1 ≤ d i := lt i
  let parentPath (i : I) := (a i).v / 2
  let vt (i : I) : parentPath i < 2^(d i - ((a i).h + 1)) := ((a i).parent (lt i) false).path
  have hs := arg.height layout.width
  have vs : WordTime x (fun i => marks (parentPath i)) :=
    (arg.path layout.width).div (WordTime.fixed x (marks 2))
  have js : ValueTime x (fun i => Numbering.fin (portWidth (a i).h)) (fun i => (a i).index) :=
    arg.position layout.width
  have atChild (i : I) : a i = childPort (ht i) (vt i) b (a i).index := by
    apply Lane.ext
    · rfl
    · change (a i).v = 2 * parentPath i + b.toNat
      rw [← side i]
      exact congrArg Lane.v ((a i).child_parent (lt i) false).symm
    · rfl
  refine ((t.here (layout.parentPort ht vt hs vs js b)).sendRule ht vt hs vs js b).congr
    (fun _ => rfl) ?_
  intro i
  rw [propext ((t.wire i).priorSend (ht i) (vt i) b (a i).index (key i))]
  exact congrArg (fun lane => [truthBit (S i lane = false)]) (atChild i).symm

theorem ReadySignals.sourceAt (t : ReadySignals x s d k p v S R)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (key : ∀ i, sourceKey (d i) (a i).h (a i).j = k i) :
    WordTime x (fun i => [truthBit (S i (a i) = false)]) := by
  let layout := t.input.layout
  refine ((arg.height layout.width).equal layout.depth).ofDecide.truthCases ?_ ?_
  · let f : {i // (a i).h = d i} → I := Subtype.val
    let env := WordTime.self (x ∘ f)
    exact (t.pull f env).sourceAtRoot (arg.pull f env) (fun i => key i.val) Subtype.property
  · let f : {i // (a i).h ≠ d i} → I := Subtype.val
    let env := WordTime.self (x ∘ f)
    have ready := t.pull f env
    have lane := arg.pull f env
    have lt (i : {i // (a i).h ≠ d i}) : (a i.val).h < d i.val :=
      lt_of_le_of_ne (a i.val).level i.property
    have parity := ((lane.path ready.input.layout.width).mod
      (WordTime.fixed (x ∘ f) (marks 2))).equal (WordTime.fixed (x ∘ f) (marks 1))
    let Side (b : Bool) := {i : {i // (a i).h ≠ d i} // decide ((a i.val).v % 2 = 1) = b}
    have branch (b : Bool) :
        WordTime (fun i : Side b => x i.val.val) (fun i => [truthBit (S i.val.val (a i.val.val) = false)]) := by
      let g : Side b → {i // (a i).h ≠ d i} := Subtype.val
      let sub := WordTime.self (x ∘ f ∘ g)
      exact (ready.pull g sub).sourceAtChild (lane.pull g sub) (fun i => key i.val.val)
        (fun i => lt i.val) b Subtype.property
    exact parity.cases (branch true) (branch false)

#print axioms Andreev.Bit.ReadySignals.sourceAt

end Andreev.Bit
