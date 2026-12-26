import Grid.GreedyRunStackMachine

/-! Simulate one stack instruction by a round trip on the single
writable tape. The bound depends only on the current stack lengths. -/
namespace Grid.GreedyRun.Stacks
open ApproxRun Control
variable {S α : Type} {k : ℕ}

private theorem keep (w : Tape (Cell α k)) : {w with cell := w.cell} = w := by cases w; rfl

private theorem ready_halt (M : Machine S α k) (s : State S α k) (t : Tape (Cell α k)) :
    (tapeMachine M).halt (base s t).control = M.halt s.control := rfl

private theorem first_seek (M : Machine S α k) (s : State S α k) (t : Tape (Cell α k))
    (i : Fin k) (H : interface (M.command s.control s.input.cell) = some i) :
    (tapeMachine M).step (base s t) = ⟨seek s.control,s.input,t.move vacant .right,s.out⟩ := by
  cases e : M.command s.control s.input.cell <;>
    simp [e,interface] at H <;>
    simp [Control.Machine.step,tapeMachine,base,ready,command,e,beginOp,keep,Head.move,Config.push]

private theorem step_to_tip (M : Machine S α k) (s : State S α k) (t : Tape (Cell α k))
    (hs : M.halt s.control = false) {f : ℤ → Cell α k} (H : Packed s.stack f)
    (T : Stored vacant f 0 t) (i : Fin k) (Hi : interface (M.command s.control s.input.cell) = some i) :
    ∃ t', Steps (tapeMachine M) (1+(s.stack i).length) (base s t) ⟨seek s.control,s.input,t',s.out⟩ ∧
      Stored vacant f (((s.stack i).length:ℤ)+1) t' := by
  have ht := Steps.single (M:=tapeMachine M) (s:=base s t) hs
  rw [first_seek M s t i Hi] at ht
  have T' : Stored vacant f ((0:ℤ)+1) (t.move vacant .right) := T.move .right
  obtain ⟨t',h,T'⟩ := seek_tip M s.control s.input s.out H i Hi 0 (s.stack i).length (by simp) _ T'
  exact ⟨t',ht.append h,T'⟩

theorem tape_step (M : Machine S α k) (s : State S α k) (t : Tape (Cell α k))
    (hs : M.halt s.control = false) (H : physical s t) (cap : ℕ) (B : Bounded s cap) :
    ∃ n ≤ 2*cap+4, ∃ t', Steps (tapeMachine M) n (base s t) (base (M.step s) t') ∧
      physical (M.step s) t' := by
  obtain ⟨f,P,T⟩ := H
  cases hc : M.command s.control s.input.cell with
  | act q mv e =>
    refine ⟨1,by omega,t,?_,?_⟩
    · have hstep : (tapeMachine M).step (base s t) = base (M.step s) t := by
        simp [Control.Machine.step,Machine.step,tapeMachine,base,ready,command,hc,beginOp,keep,Tape.move]
      rw [← hstep]
      exact Steps.single hs
    · exact ⟨f,by simpa only [Machine.step,hc] using P,T⟩
  | push i x q =>
    have I : interface (M.command s.control s.input.cell) = some i := by rw [hc]; rfl
    obtain ⟨u,h₁,U⟩ := step_to_tip M s t hs P T i I
    let n := (s.stack i).length
    let c := edit (f ((n:ℤ)+1)) i (some x)
    let g := setTrack f ((n:ℤ)+1) i (some x)
    let v := ({u with cell := c} : Tape (Cell α k)).move vacant .left
    have hb : slot u.cell i = none := U.at_cell ▸ P.tip i
    have hstep : (tapeMachine M).step ⟨seek s.control,s.input,u,s.out⟩ = ⟨rewind q,s.input,v,s.out⟩ := by
      simp [Control.Machine.step,tapeMachine,command,seek,hc,findTip,interface,hb,finishSeek,
        Head.move,Config.push,v,c,n,U.at_cell,P.tip i]
    have h₂ : Steps (tapeMachine M) 1 ⟨seek s.control,s.input,u,s.out⟩ ⟨rewind q,s.input,v,s.out⟩ := by
      rw [← hstep]
      exact Steps.single rfl
    have PG : Packed (M.step s).stack g := by simpa only [Machine.step,hc] using packed_push P i x
    have hV : Stored vacant g n v := by
      have h := (U.write c).move .left
      change Stored vacant g ((n:ℤ)+1+Virtual.offset .left) v at h
      simpa [Virtual.offset] using h
    obtain ⟨w,h₃,W⟩ := rewind_to_base M q s.input s.out PG n v hV
    refine ⟨(1+n)+1+(n+1),by have := B i; dsimp [n]; omega,w,?_,⟨g,PG,W⟩⟩
    simpa only [Machine.step,hc,base] using ((h₁.append h₂).append h₃)
  | pop i q =>
    have I : interface (M.command s.control s.input.cell) = some i := by rw [hc]; rfl
    obtain ⟨u,h₁,U⟩ := step_to_tip M s t hs P T i I
    let n := (s.stack i).length
    let a := u.move vacant .left
    have hb : slot u.cell i = none := U.at_cell ▸ P.tip i
    have hstep : (tapeMachine M).step ⟨seek s.control,s.input,u,s.out⟩ = ⟨take s.control,s.input,a,s.out⟩ := by
      simp [Control.Machine.step,tapeMachine,command,seek,hc,findTip,interface,hb,finishSeek,
        Head.move,Config.push,a,keep]
    have h₂ : Steps (tapeMachine M) 1 ⟨seek s.control,s.input,u,s.out⟩ ⟨take s.control,s.input,a,s.out⟩ := by
      rw [← hstep]
      exact Steps.single rfl
    have A : Stored vacant f n a := by simpa [a,Virtual.offset,n] using U.move .left
    cases hS : s.stack i with
    | nil =>
      have hn : n = 0 := by simp [n,hS]
      have hA : isAnchor a.cell = true := by
        apply (isAnchor_true _).mpr
        rw [A.at_cell,hn]
        exact P.1
      have hp : (tapeMachine M).step ⟨take s.control,s.input,a,s.out⟩ = ⟨ready (q none),s.input,a,s.out⟩ := by
        simp [Control.Machine.step,tapeMachine,command,take,hc,finishPop,hA,keep,Tape.move,Head.move,Config.push]
      have h₃ : Steps (tapeMachine M) 1 ⟨take s.control,s.input,a,s.out⟩ ⟨ready (q none),s.input,a,s.out⟩ := by
        rw [← hp]; exact Steps.single rfl
      have He : Function.update s.stack i [] = s.stack := by
        rw [← hS,Function.update_eq_self]
      refine ⟨(1+n)+1+1,by rw [hn]; omega,a,?_,⟨f,?_,by simpa [hn] using A⟩⟩
      · simpa only [Machine.step,hc,hS,List.head?_nil,List.tail_nil,List.length_nil,hn,base] using ((h₁.append h₂).append h₃)
      · simpa only [Machine.step,hc,hS,List.tail_nil,He] using P
    | cons x xs =>
      have hn : n = xs.length+1 := by simp [n,hS]
      have hcA : a.cell = f ((xs.length:ℤ)+1) := by simpa [hn] using A.at_cell
      have hA : isAnchor a.cell = false := by
        rw [hcA]
        cases e : isAnchor (f ((xs.length:ℤ)+1)) with
        | false => rfl
        | true => exact False.elim ((P.2 xs.length).1 ((isAnchor_true _).mp e))
      have hTop : slot a.cell i = some x := by rw [hcA]; exact P.top i x xs hS
      have hA' : isAnchor (f ((xs.length:ℤ)+1)) = false := hcA ▸ hA
      have hTop' : slot (f ((xs.length:ℤ)+1)) i = some x := P.top i x xs hS
      let c := edit (f ((xs.length:ℤ)+1)) i none
      let g := setTrack f ((xs.length:ℤ)+1) i none
      let v := ({a with cell := c} : Tape (Cell α k)).move vacant .left
      have hp : (tapeMachine M).step ⟨take s.control,s.input,a,s.out⟩ =
          ⟨rewind (q (some x)),s.input,v,s.out⟩ := by
        simp [Control.Machine.step,tapeMachine,command,take,hc,finishPop,hA,hTop,hA',hTop',Head.move,Config.push,v,c,hcA]
      have h₃ : Steps (tapeMachine M) 1 ⟨take s.control,s.input,a,s.out⟩ ⟨rewind (q (some x)),s.input,v,s.out⟩ := by
        rw [← hp]; exact Steps.single rfl
      have PG : Packed (M.step s).stack g := by simpa only [Machine.step,hc,hS,List.tail_cons] using packed_pop P i x xs hS
      have hV : Stored vacant g xs.length v := by
        have ha := (A.write c).move .left
        simpa [g,v,Virtual.offset,hn,setTrack,c] using ha
      obtain ⟨w,h₄,W⟩ := rewind_to_base M (q (some x)) s.input s.out PG xs.length v hV
      refine ⟨(1+n)+1+1+(xs.length+1),by have := B i; simp [hS] at this; omega,w,?_,⟨g,PG,W⟩⟩
      simpa only [Machine.step,hc,hS,List.head?_cons,List.length_cons,hn,base] using (((h₁.append h₂).append h₃).append h₄)

end Grid.GreedyRun.Stacks
