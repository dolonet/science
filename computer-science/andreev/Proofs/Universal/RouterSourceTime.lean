import RouterReturnTime
import NetWireTime

namespace Andreev.Bit.Compact

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

private theorem routerColorTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    WordTime x (fun i => [decide ((a i).v%2 = 1)]) :=
  ((arg.path t.width).mod (WordTime.fixed x (marks 2))).equal (WordTime.fixed x (marks 1))

private theorem sendWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (lt : ∀ i, (a i).h < d i) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerSendWire (a i) (lt i) k) := by
  have left := arg.parent t.width lt false
  have right := arg.parent t.width lt true
  have nz (i : I) : 0 < ((a i).parent (lt i) false).h := Nat.zero_lt_succ (a i).h
  have color := (routerColorTime t arg).toValue Numbering.bool
  fin_cases k
  · exact routerCfgTime (routerControlTapTime t left nz 0)
  · exact routerSrcTime t left
  · exact routerSrcTime t right
  · exact routerCfgTime (routerMaskTapTime t left nz color false)
  · exact routerOffTime t
  · exact routerOffTime t
  · exact routerOffTime t

private theorem gateWireTime (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (pos : WordTime x (fun i => marks (j i).val)) (out : ∀ i, (j i).val%4 = 2)
    (active : ∀ i, s i ≤ (j i).val/4 ∧ (j i).val/4 ≤ 2*s i) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i))
      (fun i => routerGateWire (j i) (active i) (out i) k) := by
  have four := WordTime.fixed x (marks 4)
  have block := pos.div four
  by_cases pin : k.val < 2
  · let r i : Fin (portWidth (d i)) := ⟨4*((j i).val/4)+k.val, by
      have := (j i).isLt
      have := out i
      omega⟩
    have read : WordTime x (fun i => marks (r i).val) :=
      (four.mul block).add (WordTime.fixed x (marks k.val))
    exact routerWire_eq (routerRetTime t (t.root r read))
      (fun i => by rw [routerGateWire, dif_pos pin])
  · by_cases entry : k.val < 6
    · let r i : Fin (s i+1) := ⟨(j i).val/4-s i, by have := (active i).2; omega⟩
      have read : ValueTime x (fun i => Numbering.fin (s i+1)) r := block.sub t.bound
      exact routerWire_eq
        (routerCfgTime (routerGateTapTime t read (decide (4 ≤ k.val)) (decide (k.val%2=1))))
        (fun i => by rw [routerGateWire, dif_neg pin, if_pos entry])
    · exact routerWire_eq (routerOffTime t)
        (fun i => by rw [routerGateWire, dif_neg pin, if_neg entry])

private theorem rootDataWireTime (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (pos : WordTime x (fun i => marks (j i).val)) (data : ∀ i, (j i).val/4 < s i)
    (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerRootWire (j i) k) := by
  have four := WordTime.fixed x (marks 4)
  have test := (pos.mod four).equal (WordTime.fixed x (marks 0))
  refine test.ofDecide.truthCases ?_ ?_
  · let r := fun i : {i // (j i).val%4 = 0} => i.val
    let a (i : {i // (j i).val%4 = 0}) : Fin (s (r i)) := ⟨(j (r i)).val/4,data (r i)⟩
    have idx : ValueTime (fun i => x (r i)) (fun i => Numbering.fin (s (r i))) a :=
      (pos.div four).reindex r
    have off {k : Fin 7} (nz : 2 ≤ k.val) :
        ValueTime (fun i => x (r i)) (fun i => routerWireNumber (s (r i)) (d (r i)))
          (fun i => routerRootWire (j (r i)) k) := by
      apply routerWire_eq (routerOffTime (t.reindex r))
      intro i
      rw [routerRootWire, dif_pos (data i.val), if_pos i.property]
      fin_cases k <;> first | contradiction | rfl
    fin_cases k
    · exact routerWire_eq (routerDatumTime (t.reindex r) idx)
        (fun i => by
          dsimp only
          rw [routerRootWire, dif_pos (data i.val), if_pos i.property])
    · exact routerWire_eq (routerCfgTime (routerDataTapTime (t.reindex r) idx true))
        (fun i => by
          dsimp only
          rw [routerRootWire, dif_pos (data i.val), if_pos i.property])
    · exact off (by decide)
    · exact off (by decide)
    · exact off (by decide)
    · exact off (by decide)
    · exact off (by decide)
  · exact routerWire_eq (routerOffTime (t.reindex Subtype.val))
      (fun i => by
        dsimp only
        rw [routerRootWire, dif_pos (data i.val), if_neg i.property])

private theorem rootOtherWireTime (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (pos : WordTime x (fun i => marks (j i).val)) (nondata : ∀ i, ¬ (j i).val/4 < s i)
    (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerRootWire (j i) k) := by
  have four := WordTime.fixed x (marks 4)
  have rem := pos.mod four
  have block := pos.div four
  have output := rem.equal (WordTime.fixed x (marks 2))
  have inRange := block.le ((WordTime.fixed x (marks 2)).mul t.bound)
  refine (output.ofDecide.truthAnd inRange.ofDecide).truthCases ?_ ?_
  · let r := fun i : {i // (j i).val%4 = 2 ∧ (j i).val/4 ≤ 2*s i} => i.val
    have active (i : {i // (j i).val%4 = 2 ∧ (j i).val/4 ≤ 2*s i}) :
        s (r i) ≤ (j (r i)).val/4 ∧ (j (r i)).val/4 ≤ 2*s (r i) :=
      ⟨Nat.le_of_not_gt (nondata (r i)),i.property.2⟩
    refine routerWire_eq (gateWireTime (t.reindex r) (fun i => j (r i)) (pos.reindex r)
      (fun i => i.property.1) active k) ?_
    intro i
    have na : ¬ (j i.val).val%4 < 2 := by rw [i.property.1]; omega
    dsimp only
    rw [routerRootWire, dif_neg (nondata i.val), if_neg na, dif_pos i.property.1, dif_pos (active i)]
  · let J := {i // ¬ ((j i).val%4 = 2 ∧ (j i).val/4 ≤ 2*s i)}
    let r : J → I := Subtype.val
    have test := (rem.lt (WordTime.fixed x (marks 2))).reindex r
    refine test.ofDecide.truthCases ?_ ?_
    · let K := {i : J // (j (r i)).val%4 < 2}
      let back : K → I := r ∘ Subtype.val
      by_cases zero : k.val = 0
      · exact routerWire_eq (routerRetTime (t.reindex back)
          ((t.reindex back).root (fun i => j (back i)) (pos.reindex back)))
          (fun i => by
            dsimp only
            rw [routerRootWire, dif_neg (nondata i.val.val), if_pos i.property, if_pos zero]
            rfl)
      · exact routerWire_eq (routerOffTime (t.reindex back)) (fun i => by
          dsimp only
          rw [routerRootWire, dif_neg (nondata i.val.val), if_pos i.property, if_neg zero])
    · let K := {i : J // ¬ ((j (r i)).val%4 < 2)}
      let back : K → I := r ∘ Subtype.val
      refine routerWire_eq (routerOffTime (t.reindex back)) ?_
      intro i
      dsimp only
      rw [routerRootWire, dif_neg (nondata i.val.val), if_neg i.property]
      by_cases out : (j i.val.val).val%4 = 2
      · have na : ¬ (s i.val.val ≤ (j i.val.val).val/4 ∧ (j i.val.val).val/4 ≤ 2*s i.val.val) :=
          fun yes => i.val.property ⟨out,yes.2⟩
        rw [dif_pos out, dif_neg na]
      · rw [dif_neg out]

private theorem rootWireTime (t : LayoutTime x s d) (j : ∀ i, Fin (portWidth (d i)))
    (pos : WordTime x (fun i => marks (j i).val)) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerRootWire (j i) k) := by
  have block := pos.div (WordTime.fixed x (marks 4))
  refine (block.lt t.bound).ofDecide.truthCases ?_ ?_
  · exact rootDataWireTime (t.reindex Subtype.val) (fun i => j i.val)
      (pos.reindex Subtype.val) (fun i => i.property) k
  · exact rootOtherWireTime (t.reindex Subtype.val) (fun i => j i.val)
      (pos.reindex Subtype.val) (fun i => i.property) k

theorem routerSourceWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i))
      (fun i => (routerSource (a i)).wire k) := by
  refine ((arg.height t.width).lt t.depth).ofDecide.truthCases ?_ ?_
  · let r := fun i : {i // (a i).h < d i} => i.val
    exact routerWire_eq (sendWireTime (t.reindex r) (arg.reindex r) (fun i => i.property) k)
      (fun i => by dsimp only; rw [routerSource, dif_pos i.property]; rfl)
  · let r := fun i : {i // ¬ ((a i).h < d i)} => i.val
    exact routerWire_eq (rootWireTime (t.reindex r) (fun i => (a (r i)).top)
      ((arg.position t.width).reindex r) k) (fun i => by dsimp only; rw [routerSource, dif_neg i.property]; rfl)

theorem routerSourceTableTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    WordTime x (fun i => [(routerSource (s := s i) (a i)).table]) := by
  have lt := (arg.height t.width).lt t.depth
  have color := routerColorTime t arg
  have pos := arg.position t.width
  have four := WordTime.fixed x (marks 4)
  have data := (pos.div four).lt t.bound
  have out := (pos.mod four).equal (WordTime.fixed x (marks 2))
  refine (lt.ofDecide.truthCases ?_ ?_)
  · let r := fun i : {i // (a i).h < d i} => i.val
    exact ((color.reindex r).trans (WordTime.symbol _ (fun b => [routerSendTable b]))).congr
      (fun _ => rfl) (fun i => by rw [routerSource, dif_pos i.property]; rfl)
  · let r := fun i : {i // ¬ ((a i).h < d i)} => i.val
    let choose (d o : Bool) (b : Fin 7 → Bool) :=
      if d then xor (b 0) (b 1) else if o then b (routerOpIndex (b 0) (b 1)) else b 0
    refine ((data.reindex r).two (out.reindex r) choose).congr (fun _ => rfl) ?_
    intro i
    rw [routerSource, dif_neg i.property]
    simp [choose, routerRoot, routerRootTable, Lane.top, r]
    rfl

#print axioms routerSourceWireTime
#print axioms routerSourceTableTime

end Andreev.Bit.Compact
