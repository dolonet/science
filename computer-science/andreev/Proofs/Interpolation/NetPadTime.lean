import NetWireTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}
  {a : ∀ i, Fin (s i + 1)}

private theorem padZero (arg : ValueTime x (fun i => Numbering.fin (s i + 1)) a) :
    WordTime x (fun i => [truthBit (a i = 0)]) :=
  arg.eq (show ValueTime x (fun i => Numbering.fin (s i + 1)) (fun _ => 0) from
    WordTime.fixed x (marks 0))

private def padPred {n : ℕ} (a : Fin (n + 1)) (h : a ≠ 0) : Fin n :=
  ⟨a.val - 1, by
    have ha := a.isLt
    have hn : a.val ≠ 0 := fun eq => h (Fin.ext eq)
    omega⟩

private theorem padPred_succ {n : ℕ} (a : Fin (n + 1)) (h : a ≠ 0) :
    (padPred a h).succ = a := by
  apply Fin.ext
  have hn : a.val ≠ 0 := fun eq => h (Fin.ext eq)
  change a.val - 1 + 1 = a.val
  omega

theorem LayoutTime.padWire (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^d i)
    (arg : ValueTime x (fun i => Numbering.fin (s i + 1)) a) (p : Fin 6) :
    ValueTime x (fun i => netWireNumber (s i) (d i))
      (fun i => (netPad (big i) (a i)).wire p) := by
  refine (padZero arg).truthCases ?_ ?_
  · let r := fun i : {i // a i = 0} => i.val
    let u := t.reindex r
    have output := ((WordTime.fixed (fun i => x (r i)) (marks 8)).mul u.bound).add
      (WordTime.fixed (fun i => x (r i)) (marks 2))
    have rootArg : WordTime (fun i => x (r i)) (fun i => marks (rootOutput (big (r i))).val) :=
      output.congr (fun _ => rfl) (fun i => by
        change marks (8 * s (r i) + 2) = marks (4 * (2 * s (r i)) + 2)
        rw [← Nat.mul_assoc])
    refine (u.srcWireTime (u.root _ rootArg)).congr (fun _ => rfl) ?_
    intro i
    change marks _ = marks ((netWireNumber _ _).rank ((netPad (big i.val) (a i.val)).wire p)).val
    rw [i.property]
    rfl
  · let r := fun i : {i // a i ≠ 0} => i.val
    let u := t.reindex r
    let j := fun i : {i // a i ≠ 0} => padPred (a i.val) i.property
    have pred : ValueTime (fun i => x (r i)) (fun i => Numbering.fin (s (r i))) j :=
      (WordTime.reindex arg r).sub (WordTime.fixed _ (marks 1))
    have acc : ValueTime (fun i => x (r i)) (fun i => Numbering.fin (s (r i) + 1))
        (fun i => (j i).castSucc) := pred
    have succEq (i : {i // a i ≠ 0}) : (j i).succ = a i.val :=
      padPred_succ _ _
    fin_cases p
    · refine (u.accWireTime acc).congr (fun _ => rfl) ?_
      intro i
      dsimp only
      rw [← succEq i]
      rfl
    · refine (u.cfg (u.pad pred)).congr (fun _ => rfl) ?_
      intro i
      dsimp only
      rw [← succEq i]
      rfl
    · refine (u.datum pred).congr (fun _ => rfl) ?_
      intro i
      dsimp only
      rw [← succEq i]
      rfl
    all_goals
      refine u.off.congr (fun _ => rfl) ?_
      intro i
      dsimp only
      rw [← succEq i]
      rfl

theorem LayoutTime.padTable (_t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^d i)
    (arg : ValueTime x (fun i => Numbering.fin (s i + 1)) a) :
    WordTime x (fun i => [(netPad (big i) (a i)).table]) := by
  refine (padZero arg).truthCases ?_ ?_
  · refine (WordTime.fixed _ [fun v : Fin 6 → Bool => v 0]).congr (fun _ => rfl) ?_
    intro i
    rw [i.property]
    rfl
  · refine (WordTime.fixed _ [fun v : Fin 6 → Bool => v 0 && (!(v 1) || !(v 2))]).congr
      (fun _ => rfl) ?_
    intro i
    rw [← padPred_succ (a i.val) i.property]
    rfl

#print axioms LayoutTime.padWire
#print axioms LayoutTime.padTable

end Andreev.Bit
