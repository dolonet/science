import Grid.GreedyRunGuardBits

/-! A six-state, read-only-input transducer for the guarded table. It
emits two zeros per input bit, rewinds, then emits (zero, bit) pairs.
The work head remains on its original cell. -/
namespace Grid.GreedyRun
open ApproxRun

private def command (q : Fin 6) (a w : Mark) : Instruction 6 :=
  let go (s : Fin 6) (m : Move) (out : Option Bool) : Instruction 6 :=
    ⟨s,m,.stay,w,out⟩
  match q.val with
  | 0 => match a with
    | .blank => go 2 .left none
    | .zero | .one => go 1 .stay (some false)
  | 1 => go 0 .right (some false)
  | 2 => match a with
    | .blank => go 3 .right none
    | .zero | .one => go 2 .left none
  | 3 => match a with
    | .blank => go 5 .stay none
    | .zero | .one => go 4 .stay (some false)
  | 4 => go 3 .right (some (match a with | .one => true | _ => false))
  | _ => go 5 .stay none

def guardMachine : BitMachine := ⟨6,0,fun q => q.val == 5,command⟩

private def frame (q : Fin 6) (t : Head) (out : List Bool) : Execution guardMachine :=
  ⟨q,t,⟨[],.blank,[]⟩,out⟩

private def facingRight (past next : List Mark) : Head :=
  ⟨past,next.headD .blank,next.tail⟩

private def facingLeft (past next : List Mark) : Head :=
  ⟨next.tail,next.headD .blank,past⟩

private abbrev marks (bits : List Bool) := bits.map Mark.bit

private inductive Segment : ℕ → Execution guardMachine → Execution guardMachine → Prop
  | nil (s) : Segment 0 s s
  | step {k s t} (h : guardMachine.halt s.state = false)
      (tail : Segment k (guardMachine.step s) t) : Segment (k+1) s t

private theorem segment_append {a b : ℕ} {s t u : Execution guardMachine}
    (h : Segment a s t) (h' : Segment b t u) : Segment (a+b) s u := by
  induction h with
  | nil => simpa only [Nat.zero_add] using h'
  | step hn _ ih =>
    rw [Nat.succ_add]
    exact Segment.step hn (ih h')

private theorem segment_result {k : ℕ} {s t : Execution guardMachine}
    (h : Segment k s t) (ht : guardMachine.halt t.state = true) (slack : ℕ) :
    guardMachine.simulate (k+slack) s = some t.reverseOutput.reverse := by
  induction h with
  | nil => cases slack <;> simp [BitMachine.simulate,ht]
  | step hn _ ih => simpa only [Nat.succ_add,BitMachine.simulate,hn,Bool.false_eq_true,if_false] using ih ht

private theorem forward (bits : List Bool) (past far : List Mark) (out : List Bool) :
    Segment (2*bits.length) (frame 0 (facingRight past (marks bits ++ far)) out)
      (frame 0 (facingRight ((marks bits).reverse ++ past) far)
        (List.replicate (2*bits.length) false ++ out)) := by
  induction bits generalizing past out with
  | nil => exact Segment.nil _
  | cons b bits ih =>
    have h : Segment 2 (frame 0 (facingRight past (marks (b::bits)++far)) out)
        (frame 0 (facingRight (Mark.bit b::past) (marks bits++far)) (false::false::out)) := by
      cases b <;> exact Segment.step rfl (Segment.step rfl (Segment.nil _))
    have H := segment_append h (ih (Mark.bit b::past) (false::false::out))
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm 2 (2*bits.length),List.map_cons,
      List.reverse_cons,List.append_assoc,List.singleton_append,List.replicate_add,
      show List.replicate 2 false = [false,false] by rfl,List.cons_append,List.nil_append] using H

private theorem rewind (bits : List Bool) (past : List Mark) (out : List Bool) :
    Segment bits.length (frame 2 (facingLeft past (marks bits)) out)
      (frame 2 (facingLeft ((marks bits).reverse ++ past) []) out) := by
  induction bits generalizing past with
  | nil => exact Segment.nil _
  | cons b bs ih =>
    refine Segment.step (s := frame 2 (facingLeft past (marks (b::bs))) out) rfl ?_
    have H := ih (Mark.bit b::past)
    cases b <;> simpa only [marks,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append] using H

private theorem interleave (bits : List Bool) (past far : List Mark) (out : List Bool) :
    Segment (2*bits.length) (frame 3 (facingRight past (marks bits ++ far)) out)
      (frame 3 (facingRight ((marks bits).reverse ++ past) far) ((pairs bits).reverse ++ out)) := by
  induction bits generalizing past out with
  | nil => exact Segment.nil _
  | cons b bits ih =>
    have h : Segment 2 (frame 3 (facingRight past (marks (b::bits)++far)) out)
        (frame 3 (facingRight (Mark.bit b::past) (marks bits++far)) (b::false::out)) := by
      cases b <;> exact Segment.step rfl (Segment.step rfl (Segment.nil _))
    have H := segment_append h (ih (Mark.bit b::past) (b::false::out))
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm 2 (2*bits.length),List.map_cons,
      List.reverse_cons,List.append_assoc,List.singleton_append,pairs] using H

private theorem prefix_rewind (bits : List Bool) (out : List Bool) :
    Segment 1 (frame 0 (facingRight (marks bits.reverse) []) out)
      (frame 2 (facingLeft [.blank] (marks bits.reverse)) out) := by
  exact Segment.step rfl (Segment.nil _)

private theorem rewind_body (bits : List Bool) (out : List Bool) :
    Segment 1 (frame 2 (facingLeft (marks bits ++ [.blank]) []) out)
      (frame 3 (facingRight [.blank] (marks bits ++ [.blank])) out) := by
  exact Segment.step rfl (Segment.nil _)

private theorem finish (past : List Mark) (out : List Bool) :
    Segment 1 (frame 3 (facingRight past [.blank]) out)
      (frame 5 (facingRight past [.blank]) out) := by
  exact Segment.step rfl (Segment.nil _)

private theorem initial (bits : List Bool) :
    guardMachine.initial bits = frame 0 (facingRight [] (marks bits ++ [])) [] := by
  simp only [List.append_nil]
  cases bits <;> rfl

theorem guardMachine_run (bits : List Bool) : (guardMachine.run 5 1 bits).1 = some (guardBits bits) := by
  let zeros := List.replicate (2*bits.length) false
  let out := (pairs bits).reverse ++ zeros
  have h₀ := forward bits [] [] []
  simp only [List.append_nil,← List.map_reverse] at h₀
  have h₁ := segment_append h₀ (prefix_rewind bits zeros)
  have hR := rewind bits.reverse [.blank] zeros
  simp only [List.length_reverse,← List.map_reverse,List.reverse_reverse] at hR
  have h₂ := segment_append h₁ hR
  have h₃ := segment_append h₂ (rewind_body bits zeros)
  have h₄ := segment_append h₃ (interleave bits [.blank] [.blank] zeros)
  have h₅ := segment_append h₄ (finish ((marks bits).reverse++[.blank]) out)
  have hr := segment_result h₅ rfl 2
  have hf : 2*bits.length+1+bits.length+1+2*bits.length+1+2 = 5*(bits.length+1)^1 := by
    simp only [pow_one]; omega
  rw [hf] at hr
  have he : out.reverse = guardBits bits := by
    simp [out,zeros,guardBits,List.reverse_replicate]
  rw [BitMachine.run,initial]
  simpa only [frame,List.append_nil,he] using hr

theorem guardMachine_table (T : Truth) :
    (guardMachine.run 5 1 T.bits).1 = some (guardTable T).bits := by
  rw [guardMachine_run,guardBits_exact]

end Grid.GreedyRun
