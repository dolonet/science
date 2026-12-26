import Grid.GreedyRunFramePair

/-! Read the endpoint slots and restore the unary arity while
skipping the starts. The stream then returns to the next frame. -/
namespace Grid.GreedyRun.FrameCode
open ApproxRun Complexity Complexity.Stream ScanDigits Control Pipeline.Binary
open Capture (Memory tracks arity otherArity indexWord tempWord raw scratch)
open Stacks (Trace)

theorem skip_first (saved : Memory) (h : Head) (out : List Bool) (n : ℕ)
    (digits bits : List Bool) (a b : Bool) :
    Trace machine 2 (state start saved h out n 0 digits (a::b::bits))
      (state loop saved h out n 0 digits bits) := by
  let t := state firstSkip saved h out n 0 digits (b::bits)
  have e₁ : machine.step (state start saved h out n 0 digits (a::b::bits)) = t := by
    simp only [Stacks.Machine.step,machine,state,start,pc,config,mem_raw,List.map_cons,List.head?_cons,
      List.tail_cons ,t]
    rw [← List.map_cons,up_raw]
  have e₂ : machine.step t = state loop saved h out n 0 digits bits := by
    simp only [Stacks.Machine.step,machine,state,firstSkip,pc,config,mem_raw,List.map_cons,List.head?_cons,
      List.tail_cons,up_raw,t]
  have h₁ : Trace machine 1 _ t := by rw [← e₁]; exact .single rfl
  have h₂ : Trace machine 1 t (state loop saved h out n 0 digits bits) := by rw [← e₂]; exact .single rfl
  exact h₁.append h₂

theorem skip_four (saved : Memory) (h : Head) (out : List Bool) (n : ℕ)
    (digits bits : List Bool) (a b c d : Bool) :
    Trace machine 5 (state loop saved h out 0 n digits (a::b::c::d::bits))
      (state restore saved h out 0 n digits bits) := by
  have e₀ : machine.step (state loop saved h out 0 n digits (a::b::c::d::bits)) =
      state skip0 saved h out 0 n digits (a::b::c::d::bits) := by
    have H := up_arity saved 0 n 0 digits (a::b::c::d::bits)
    simp only [Stacks.Machine.step,machine,state,loop,pc,config,mem_arity,List.replicate,List.head?_nil,List.tail_nil]
    exact congrArg (fun s => Stacks.State.mk skip0 h s out) H
  have e₁ : machine.step (state skip0 saved h out 0 n digits (a::b::c::d::bits)) =
      state skip1 saved h out 0 n digits (b::c::d::bits) := by
    simp only [Stacks.Machine.step,machine,state,skip0,pc,config,mem_raw,List.map_cons,List.head?_cons,
      List.tail_cons]
    exact congrArg (fun s => Stacks.State.mk skip1 h s out) (up_raw saved 0 n digits _ (b::c::d::bits))
  have e₂ : machine.step (state skip1 saved h out 0 n digits (b::c::d::bits)) =
      state skip2 saved h out 0 n digits (c::d::bits) := by
    simp only [Stacks.Machine.step,machine,state,skip1,pc,config,mem_raw,List.map_cons,List.head?_cons,
      List.tail_cons]
    exact congrArg (fun s => Stacks.State.mk skip2 h s out) (up_raw saved 0 n digits _ (c::d::bits))
  have e₃ : machine.step (state skip2 saved h out 0 n digits (c::d::bits)) =
      state skip3 saved h out 0 n digits (d::bits) := by
    simp only [Stacks.Machine.step,machine,state,skip2,pc,config,mem_raw,List.map_cons,List.head?_cons,
      List.tail_cons]
    exact congrArg (fun s => Stacks.State.mk skip3 h s out) (up_raw saved 0 n digits _ (d::bits))
  have e₄ : machine.step (state skip3 saved h out 0 n digits (d::bits)) =
      state restore saved h out 0 n digits bits := by
    simp only [Stacks.Machine.step,machine,state,skip3,pc,config,mem_raw,List.map_cons,List.head?_cons,
      List.tail_cons,up_raw]
  have H₀ : Trace machine 1 _ _ := .single (s:=state loop saved h out 0 n digits (a::b::c::d::bits)) rfl
  have H₁ : Trace machine 1 _ _ := .single (s:=state skip0 saved h out 0 n digits (a::b::c::d::bits)) rfl
  have H₂ : Trace machine 1 _ _ := .single (s:=state skip1 saved h out 0 n digits (b::c::d::bits)) rfl
  have H₃ : Trace machine 1 _ _ := .single (s:=state skip2 saved h out 0 n digits (c::d::bits)) rfl
  have H₄ : Trace machine 1 _ _ := .single (s:=state skip3 saved h out 0 n digits (d::bits)) rfl
  rw [e₀] at H₀
  rw [e₁] at H₁
  rw [e₂] at H₂
  rw [e₃] at H₃
  rw [e₄] at H₄
  exact (((H₀.append H₁).append H₂).append H₃).append H₄

theorem restore_starts (saved : Memory) (h : Head) (out : List Bool)
    (digits starts bits : List Bool) (n : ℕ) :
    Trace machine (3*starts.length+1) (state restore saved h out n starts.length digits (starts++bits))
      (state termEnd saved h out (n+starts.length) 0 digits bits) := by
  induction starts generalizing n with
  | nil =>
    have he : machine.step (state restore saved h out n 0 digits bits) = state termEnd saved h out n 0 digits bits := by
      have H := up_held saved n 0 0 digits bits
      simp only [Stacks.Machine.step,machine,state,restore,pc,config,mem_held,List.replicate,List.head?_nil,List.tail_nil]
      exact congrArg (fun s => Stacks.State.mk termEnd h s out) H
    simp only [List.length_nil,List.nil_append,Nat.mul_zero,Nat.zero_add,Nat.add_zero,← he]
    exact .single rfl
  | cons a xs ih =>
    let t := state restorePush saved h out n xs.length digits (a::(xs++bits))
    let u := state skipStart saved h out (n+1) xs.length digits (a::(xs++bits))
    let v := state restore saved h out (n+1) xs.length digits (xs++bits)
    have e₁ : machine.step (state restore saved h out n (a::xs).length digits ((a::xs)++bits)) = t := by
      simp only [Stacks.Machine.step,machine,state,restore,pc,config,mem_held,List.length_cons,List.replicate_succ,
        List.head?_cons,List.tail_cons,up_held,List.cons_append,t]
    have e₂ : machine.step t = u := by
      simp only [Stacks.Machine.step,machine,state,t,u,restorePush,pc,config,mem_arity,← List.replicate_succ,up_arity]
    have e₃ : machine.step u = v := by
      simp only [Stacks.Machine.step,machine,state,u,v,skipStart,pc,config,mem_raw,List.map_cons,List.head?_cons,
        List.tail_cons,up_raw]
    have h₁ : Trace machine 1 _ t := by rw [← e₁]; exact .single rfl
    have h₂ : Trace machine 1 t u := by rw [← e₂]; exact .single rfl
    have h₃ : Trace machine 1 u v := by rw [← e₃]; exact .single rfl
    have HR := ((h₁.append h₂).append h₃).append (ih (n+1))
    have he : 1+1+1+(3*xs.length+1) = 3*(a::xs).length+1 := by simp; omega
    have hb : n+1+xs.length = n+(a::xs).length := by simp; omega
    rwa [he,hb] at HR

end Grid.GreedyRun.FrameCode
