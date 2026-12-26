import Grid.PortSeek

namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

variable (i : Fin k)

def pull (i : Fin k) : Block k Unit :=
  ⟨Fin 4,inferInstance,0,fun j m => match j.val with
    | 0 => .act (.inl 1) .left none
    | 1 => match m with
      | .blank => .push i .openTree (.inr ())
      | _ => .push i .closeTree (.inl 2)
    | 2 => .push i (match m with | .one => .one | _ => .zero) (.inl 3)
    | _ => .push i .openTree (.inl 0)⟩

def sequenceBits (xs : List Bool) := xs.bind (encode .bit)

theorem pull_one (l : List Mark) (b : Bool) (a : Mark) (r : List Mark) (s : List Symbol) :
    Trace (pull i).machine 4
      (Block.state (.inl (pull i).entry) ⟨⟨Mark.bit b::l,a,r⟩,loaded i s,[]⟩)
      (Block.state (.inl (pull i).entry)
        ⟨⟨l,Mark.bit b,a::r⟩,loaded i (encode .bit b ++ s),[]⟩) := by
  cases b <;> refine .cons rfl (.cons rfl (.cons rfl (.cons rfl ?_))) <;>
    simp only [GreedyRun.Stacks.Machine.step,pull,Block.machine,Block.state,Head.move,Mark.bit,Op.map,
      loaded_here,loaded_update,List.tail_cons,List.headD_cons,encode,enclose,
      Symbol.digit,List.cons_append,List.nil_append] <;> exact .nil _

theorem pull_steps (xs : List Bool) (a : Mark) (r : List Mark) (s : List Symbol) :
    ∃ h : Head, (pull i).Run (4*xs.length+2)
      ⟨⟨(xs.map Mark.bit).reverse,a,r⟩,loaded i s,[]⟩ ()
      ⟨h,loaded i (.openTree::(sequenceBits xs ++ s)),[]⟩ := by
  induction xs using List.reverseRecOn generalizing a r s with
  | nil =>
    refine ⟨⟨[],.blank,a::r⟩,Trace.cons rfl (.cons rfl ?_)⟩
    simp only [GreedyRun.Stacks.Machine.step,pull,Block.machine,Block.state,Head.move,Mark.bit,
      loaded_here,loaded_update,List.tail_nil,List.headD_nil,sequenceBits,List.nil_bind,
      List.reverse_nil,List.map_nil,List.nil_append]
    exact .nil _
  | append_singleton ys b ih =>
    obtain ⟨h,hh⟩ := ih (Mark.bit b) (a::r) (encode .bit b ++ s)
    refine ⟨h,?_⟩
    rw [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,
      List.singleton_append,show 4*(ys++[b]).length+2 = 4+(4*ys.length+2) by
        simp only [List.length_append,List.length_singleton]; omega]
    simp only [sequenceBits,List.append_bind,List.cons_bind,List.nil_bind,List.append_nil,List.append_assoc]
    exact (pull_one i _ b a r s).append hh

def capture (i : Fin k) := (seek k).sequence ((Block.push i .closeTree).sequence (pull i))

theorem capture_run (xs : List Bool) :
    ∃ h : Head, (capture i).Run (xs.length+1+(1+(4*xs.length+2)))
      ⟨Head.readInput xs,blank k,[]⟩ () ⟨h,loaded i (encode (.seq .bit) xs),[]⟩ := by
  obtain ⟨h,hh⟩ := pull_steps i xs .blank [] [.closeTree]
  exact ⟨h,Block.sequence_run _ _ (seek_run xs)
    (Block.sequence_run _ _ (Block.push_run i .closeTree _) hh)⟩

end Grid.FiniteLower.Port
