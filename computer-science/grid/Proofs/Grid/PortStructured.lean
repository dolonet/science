import Grid.PortRaw

/-! A second input convention transports structured values such as
the pair consisting of the instance and its certificate. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

variable (i : Fin k)

def parse (i : Fin k) : Block k Unit :=
  ⟨Bool ⊕ Bool,inferInstance,.inl false,fun j m => match j with
    | .inl false => .act (.inl (.inl true)) .left none
    | .inl true => match m with
      | .blank => .act (.inr ()) .stay none
      | .zero => .act (.inl (.inr false)) .left none
      | .one => .act (.inl (.inr true)) .left none
    | .inr b => .push i (Symbol.ofPair (match m with | .one => true | _ => false) b)
        (.inl (.inl false))⟩

theorem parse_one (l : List Mark) (x : Symbol) (a : Mark) (r : List Mark) (s : List Symbol) :
    ∃ b t, Trace (parse i).machine 3
      (Block.state (.inl (parse i).entry)
        ⟨⟨(x.bits.map Mark.bit).reverse ++ l,a,r⟩,loaded i s,[]⟩)
      (Block.state (.inl (parse i).entry)
        ⟨⟨l,b,t⟩,loaded i (x::s),[]⟩) := by
  refine ⟨(x.bits.map Mark.bit).headD .blank,((x.bits.map Mark.bit).tail ++ a::r),?_⟩
  cases x <;> refine Trace.cons rfl (.cons rfl (.cons rfl ?_)) <;>
    simp only [GreedyRun.Stacks.Machine.step,parse,Block.machine,Block.state,Head.move,Mark.bit,
      loaded_here,loaded_update,List.tail_cons,List.headD_cons,Symbol.bits,Symbol.ofPair,
      List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.cons_append,
      List.nil_append] <;> exact .nil _

theorem encode_append (xs ys : List Symbol) :
    encodeBits (xs ++ ys) = encodeBits xs ++ encodeBits ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.bits ++ encodeBits (xs ++ ys) = (x.bits ++ encodeBits xs) ++ encodeBits ys
    rw [ih,List.append_assoc]

theorem parse_steps (xs : List Symbol) (a : Mark) (r : List Mark) (s : List Symbol) :
    ∃ h : Head, (parse i).Run (3*xs.length+2)
      ⟨⟨((encodeBits xs).map Mark.bit).reverse,a,r⟩,loaded i s,[]⟩ ()
      ⟨h,loaded i (xs ++ s),[]⟩ := by
  induction xs using List.reverseRecOn generalizing a r s with
  | nil => exact ⟨⟨[],.blank,a::r⟩,Trace.cons rfl (.cons rfl (.nil _))⟩
  | append_singleton ys x ih =>
    obtain ⟨b,t,hx⟩ := parse_one i ((encodeBits ys).map Mark.bit).reverse x a r s
    obtain ⟨h,hh⟩ := ih b t (x::s)
    refine ⟨h,?_⟩
    rw [encode_append,show encodeBits [x] = x.bits by simp [encodeBits],
      List.map_append,List.reverse_append,List.append_assoc,List.singleton_append,
      show 3*(ys++[x]).length+2 = 3+(3*ys.length+2) by
        simp only [List.length_append,List.length_singleton]; omega]
    exact hx.append hh

def captureTree (i : Fin k) := (seek k).sequence (parse i)

theorem capture_tree (xs : List Symbol) :
    ∃ h : Head, (captureTree i).Run ((encodeBits xs).length+1+(3*xs.length+2))
      ⟨Head.readInput (encodeBits xs),blank k,[]⟩ () ⟨h,loaded i xs,[]⟩ := by
  obtain ⟨h,hh⟩ := parse_steps i xs .blank [] []
  rw [loaded_empty,List.append_nil] at hh
  exact ⟨h,Block.sequence_run _ _ (seek_run _) hh⟩

end Grid.FiniteLower.Port
