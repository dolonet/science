import NetWireTime

namespace Andreev.Bit

private def laneAtPosition {d : ℕ} (a : Lane d) (j : ℕ) (hj : j < portWidth a.h) :
    Lane d :=
  atLane a.level a.path ⟨j, hj⟩

private theorem leafCodeWire {s d : ℕ} (a : Lane d) (c : Fin 4)
    (height : a.h = 0) (valid : 1 ≤ c.val ∧ c.val ≤ a.j) :
    netReturnCodeWire s a c =
      srcWire (laneAtPosition a (c.val - 1) (by
        have := a.pos
        omega)) := by
  rcases a with ⟨h, v, j, ht, vt, jp⟩
  change h = 0 at height
  subst h
  exact dif_pos valid

private theorem leafCodeOff {s d : ℕ} (a : Lane d) (c : Fin 4)
    (height : a.h = 0) (invalid : ¬ (1 ≤ c.val ∧ c.val ≤ a.j)) :
    netReturnCodeWire s a c = offWire := by
  rcases a with ⟨h, v, j, ht, vt, jp⟩
  change h = 0 at height
  subst h
  exact dif_neg invalid

private theorem nodeCodeOne {s d : ℕ} (a : Lane d) (height : 0 < a.h)
    (odd : a.j % 2 = 1) :
    netReturnCodeWire s a 1 =
      srcWire (laneAtPosition a (2 * (a.j / 2)) ((Nat.mul_div_le _ _).trans_lt a.pos)) := by
  rcases a with ⟨h, v, j, ht, vt, jp⟩
  cases h with
  | zero => exact (Nat.not_lt_zero _ height).elim
  | succ h =>
    change j % 2 = 1 at odd
    simp only [netReturnCodeWire, netReturnNodeWire, odd, and_self, if_true]
    rfl

private theorem nodeCodeOneOff {s d : ℕ} (a : Lane d) (height : 0 < a.h)
    (even : a.j % 2 ≠ 1) :
    netReturnCodeWire s a 1 = offWire := by
  rcases a with ⟨h, v, j, ht, vt, jp⟩
  cases h with
  | zero => exact (Nat.not_lt_zero _ height).elim
  | succ h =>
    have two : (1 : Fin 4) ≠ 2 := by decide
    have three : (1 : Fin 4) ≠ 3 := by decide
    simp [netReturnCodeWire, netReturnNodeWire, even, two, three]

private theorem nodeCodeChild {s d : ℕ} (a : Lane d) (height : 0 < a.h) (b : Bool) :
    netReturnCodeWire s a (if b then 3 else 2) = retWire (a.child height b) := by
  rcases a with ⟨h, v, j, ht, vt, jp⟩
  cases h with
  | zero => exact (Nat.not_lt_zero _ height).elim
  | succ h =>
    have oneTwo : (2 : Fin 4) ≠ 1 := by decide
    have oneThree : (3 : Fin 4) ≠ 1 := by decide
    have twoThree : (3 : Fin 4) ≠ 2 := by decide
    cases b <;> simp [netReturnCodeWire, netReturnNodeWire, oneTwo, oneThree, twoThree] <;> rfl

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}
  {a : ∀ i, Lane (d i)}

private theorem wireTime_congr {u v : ∀ i, NetWire (s i) (d i)}
    (time : ValueTime x (fun i => netWireNumber (s i) (d i)) u)
    (eq : ∀ i, u i = v i) : ValueTime x (fun i => netWireNumber (s i) (d i)) v :=
  time.congr (fun _ => rfl) (fun i => by rw [eq i])

private theorem laneAtPositionTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    {j : I → ℕ} (hj : ∀ i, j i < portWidth (a i).h)
    (pos : WordTime x (fun i => marks (j i))) :
    ValueTime x (fun i => laneNumber (d i)) (fun i => laneAtPosition (a i) (j i) (hj i)) :=
  ValueTime.lane _ t.width (arg.height t.width) (arg.path t.width) pos

private theorem leafCodeTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (height : ∀ i, (a i).h = 0) (c : Fin 4) (hc : 1 ≤ c.val) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => netReturnCodeWire (s i) (a i) c) := by
  have test := WordTime.ofDecide ((WordTime.fixed x (marks c.val)).le (arg.position t.width))
  refine test.truthCases ?_ ?_
  · let r := fun i : {i // c.val ≤ (a i).j} => i.val
    have src := laneAtPositionTime (t.reindex r) (arg.reindex r)
      (j := fun _ => c.val - 1) (fun i => by
        change c.val - 1 < portWidth (a i.val).h
        have := (a i.val).pos
        have := i.property
        omega)
      (WordTime.fixed (x ∘ r) (marks (c.val - 1)))
    exact wireTime_congr ((t.reindex r).srcWireTime src)
      (fun i => (leafCodeWire (a i.val) c (height i.val) ⟨hc, i.property⟩).symm)
  · let r := fun i : {i // ¬ c.val ≤ (a i).j} => i.val
    exact wireTime_congr (t.reindex r).off
      (fun i => (leafCodeOff (a i.val) c (height i.val) (fun valid => i.property valid.2)).symm)

private theorem nodeCodeOneTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (height : ∀ i, 0 < (a i).h) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => netReturnCodeWire (s i) (a i) 1) := by
  have two := WordTime.fixed x (marks 2)
  have pos := arg.position t.width
  have test := WordTime.ofDecide ((pos.mod two).equal (WordTime.fixed x (marks 1)))
  refine test.truthCases ?_ ?_
  · let r := fun i : {i // (a i).j % 2 = 1} => i.val
    have src := laneAtPositionTime (t.reindex r) (arg.reindex r)
      (fun i => (Nat.mul_div_le (a i.val).j 2).trans_lt (a i.val).pos)
      ((two.mul (pos.div two)).reindex r)
    exact wireTime_congr ((t.reindex r).srcWireTime src)
      (fun i => (nodeCodeOne (a i.val) (height i.val) i.property).symm)
  · let r := fun i : {i // (a i).j % 2 ≠ 1} => i.val
    exact wireTime_congr (t.reindex r).off
      (fun i => (nodeCodeOneOff (a i.val) (height i.val) i.property).symm)

private theorem nodeCodeChildTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a)
    (height : ∀ i, 0 < (a i).h) (b : Bool) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => netReturnCodeWire (s i) (a i) (if b then 3 else 2)) :=
  wireTime_congr (t.retWireTime (arg.child t.width height b))
    (fun i => (nodeCodeChild (a i) (height i) b).symm)

private theorem returnCodeTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (c : Fin 4) (hc : 1 ≤ c.val) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => netReturnCodeWire (s i) (a i) c) := by
  have test := WordTime.ofDecide ((arg.height t.width).equal (WordTime.fixed x (marks 0)))
  refine test.truthCases ?_ ?_
  · exact leafCodeTime (t.reindex Subtype.val) (arg.reindex Subtype.val)
      (fun i => i.property) c hc
  · have height (i : {i // (a i).h ≠ 0}) : 0 < (a i.val).h :=
      Nat.pos_of_ne_zero i.property
    fin_cases c
    · exact (Nat.not_succ_le_zero _ hc).elim
    · exact nodeCodeOneTime (t.reindex Subtype.val) (arg.reindex Subtype.val) height
    · exact nodeCodeChildTime (t.reindex Subtype.val) (arg.reindex Subtype.val) height false
    · exact nodeCodeChildTime (t.reindex Subtype.val) (arg.reindex Subtype.val) height true

theorem LayoutTime.returnWire (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => (netReturn (s i) (a i)).wire p) := by
  fin_cases p
  · exact t.cfg (t.ret arg false)
  · exact t.cfg (t.ret arg true)
  · exact returnCodeTime t arg 1 (by decide)
  · exact returnCodeTime t arg 2 (by decide)
  · exact returnCodeTime t arg 3 (by decide)
  · exact t.off

#print axioms LayoutTime.returnWire

end Andreev.Bit
