import Grid.GreedyRunVirtualView
import Grid.GreedyRunControl

/-! Decompose a virtual input move into at most two single-head
instructions. The only remembered observation is the next zone. -/
namespace Grid.GreedyRun.Virtual
open ApproxRun Control

abbrev Reply := Zone × Zone × Bool
abbrev Phase := Zone ⊕ Reply

def resolve (r : Reply) (s : Mark) : Move × Zone :=
  if blank s then (if r.2.2 then .right else .stay,r.1) else (.stay,r.2.1)

def movePlan (z : Zone) : Move → Move × Phase
  | .stay => (.stay,.inl z)
  | .left => match z with
    | .before => (.right,.inl .before)
    | .lowEven => (.right,.inr (.before,.lowOdd,false))
    | .lowOdd => (.stay,.inl .lowEven)
    | .highEven => (.left,.inr (.lowOdd,.highOdd,true))
    | .highOdd => (.stay,.inl .highEven)
    | .after => (.left,.inr (.after,.highOdd,false))
  | .right => match z with
    | .before => (.left,.inr (.before,.lowEven,false))
    | .lowEven => (.stay,.inl .lowOdd)
    | .lowOdd => (.left,.inr (.highEven,.lowEven,true))
    | .highEven => (.stay,.inl .highOdd)
    | .highOdd => (.right,.inr (.after,.highEven,false))
    | .after => (.right,.inl .after)

def perform {α : Type} (get : α → Mark) (move : α → Move → α)
    (z : Zone) (a : α) (m : Move) : Zone × α :=
  let p := movePlan z m
  let b := move a p.1
  match p.2 with
  | .inl z => (z,b)
  | .inr r =>
    let (mv,z) := resolve r (get b)
    (z,move b mv)

theorem perform_eq {α : Type} (get : α → Mark) (move : α → Move → α)
    (rest : ∀ a, move a .stay = a) (z : Zone) (a : α) (m : Move) :
    perform get move z a m = advance get (move · .left) (move · .right) z a m := by
  cases m <;> cases z <;> simp [perform,movePlan,advance,resolve,rest] <;> split_ifs <;> simp [rest]

def headStep (z : Zone) (h : Head) (m : Move) : Zone × Head := perform Head.cell Head.move z h m

theorem perform_view {bits p h} (V : View bits p h) (z : Zone) (mv : Move) :
    let H := headStep z h mv
    let P := stepPos bits z p mv
    H.1 = P.1 ∧ View bits P.2 H.2 := by
  let Q := movePlan z mv
  let hp := h.move Q.1
  let pos := p+offset Q.1
  have hv : View bits pos hp := V.move Q.1
  have he : stepPos bits z p mv = perform (readAt bits) (fun p m => p+offset m) z p mv := by
    rw [perform_eq (rest:=fun a => by simp [offset])]
    rfl
  cases hq : Q.2 with
  | inl a =>
    have hq' : (movePlan z mv).2 = .inl a := hq
    simp only [headStep,he,perform,hq']
    exact ⟨True.intro,hv⟩
  | inr r =>
    have hq' : (movePlan z mv).2 = .inr r := hq
    have hp' : (h.move (movePlan z mv).1).cell = readAt bits (p+offset ((movePlan z mv).1)) := hv.current
    simp only [headStep,he,perform,hq',hp']
    exact ⟨True.intro,hv.move _⟩

abbrev ProxyState (M : BitMachine) := Option (Fin M.states × Phase)

def ready (M : BitMachine) (z : Zone) (h : Head) (s : Execution M) : Config (ProxyState M) Mark :=
  ⟨some (s.state,Sum.inl z),h,Tape.ofHead s.work,s.reverseOutput⟩

def proxy (M : BitMachine) : Machine (ProxyState M) Mark where
  start := none
  blank := .blank
  halt
    | some (q,Sum.inl _) => M.halt q
    | _ => false
  command
    | none,i,w => if blank i then
        ⟨some (M.start,Sum.inl Zone.lowEven),.left,w,.stay,none⟩ else
        ⟨none,.right,w,.stay,none⟩
    | some (q,Sum.inl z),i,w =>
      let a := M.next q (mark z i) w
      let (mv,k) := movePlan z a.inputMove
      ⟨some (a.state,k),mv,a.write,a.workMove,a.emit⟩
    | some (q,Sum.inr r),i,w =>
      let (mv,z) := resolve r i
      ⟨some (q,Sum.inl z),mv,w,.stay,none⟩

theorem ready_halt (M : BitMachine) (z : Zone) (h : Head) (s : Execution M) :
    (proxy M).halt (ready M z h s).control = M.halt s.state := rfl

theorem virtual_step (M : BitMachine) (bits : List Bool) (hn : 0 < bits.length)
    (s : Execution M) (h : Head) (v p : ℤ) (z : Zone)
    (hs : M.halt s.state = false) (V : View (guardBits bits) v s.input) (P : View bits p h)
    (I : invariant bits.length z v p) :
    let mv := (M.next s.state s.input.cell s.work.cell).inputMove
    let H := headStep z h mv
    let Q := stepPos bits z p mv
    ∃ k ≤ 2, Steps (proxy M) k (ready M z h s) (ready M H.1 H.2 (M.step s)) ∧
      View (guardBits bits) (v+offset mv) (M.step s).input ∧
      View bits Q.2 H.2 ∧ invariant bits.length H.1 (v+offset mv) Q.2 := by
  have he : mark z h.cell = s.input.cell := by
    rw [P.current,V.current,mark_correct bits I]
  let a := M.next s.state s.input.cell s.work.cell
  let d := movePlan z a.inputMove
  let H := headStep z h a.inputMove
  let Q := stepPos bits z p a.inputMove
  obtain ⟨hp,hq⟩ := perform_view P z a.inputMove
  have hi := advance_correct bits hn I a.inputMove
  change H.1 = Q.1 at hp
  change invariant bits.length Q.1 (v+offset a.inputMove) Q.2 at hi
  rw [← hp] at hi
  have hv : View (guardBits bits) (v+offset a.inputMove) (M.step s).input := V.move _
  change ∃ k ≤ 2, Steps (proxy M) k (ready M z h s) (ready M H.1 H.2 (M.step s)) ∧ _
  refine ⟨if d.2.isLeft then 1 else 2,by split <;> decide,?_,hv,hq,hi⟩
  have hstep : (proxy M).step (ready M z h s) =
      ⟨some (a.state,d.2),h.move d.1,Tape.ofHead (M.step s).work,(M.step s).reverseOutput⟩ := by
    simp only [proxy,Machine.step,ready,he,d,a,BitMachine.step,Tape.ofHead]
    cases (M.next s.state s.input.cell s.work.cell).workMove <;> rfl
  cases hd : d.2 with
  | inl z' =>
    have hd' : (movePlan z a.inputMove).2 = .inl z' := hd
    have heq : H = (z',h.move d.1) := by simp only [H,headStep,perform,hd']
    simp only [hd,Sum.isLeft,if_true]
    refine Steps.cons (s:=ready M z h s) hs ?_
    rw [hstep,hd,heq]
    exact .nil _
  | inr r =>
    let c := resolve r (h.move d.1).cell
    have hd' : (movePlan z a.inputMove).2 = .inr r := hd
    have heq : H = (c.2,(h.move d.1).move c.1) := by simp only [H,headStep,perform,hd',c]
    simp only [hd,Sum.isLeft,Bool.false_eq_true,if_false]
    refine Steps.cons (s:=ready M z h s) hs ?_
    rw [hstep,hd,heq]
    refine Steps.cons rfl ?_
    exact .nil _

end Grid.GreedyRun.Virtual
