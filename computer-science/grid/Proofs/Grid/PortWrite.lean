import Grid.PortRaw

/-! A fixed three-transition output routine per symbol. In raw mode
only digit leaves are printed. In structured mode each tree symbol is
sent as its canonical pair of bits. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

variable (i : Fin k)

def first (raw : Bool) (x : Symbol) : Option Bool :=
  if raw then none else x.bits.head?

def second (raw : Bool) (x : Symbol) : Option Bool :=
  if raw then match x with
    | .zero => some false
    | .one => some true
    | _ => none
  else x.bits.get? 1

def send (raw : Bool) (x : Symbol) := (first raw x).toList ++ (second raw x).toList

def write (i : Fin k) (raw : Bool) : Block k Unit :=
  ⟨Unit ⊕ (Symbol × Bool),inferInstance,.inl (), fun l _ =>
    match l with
    | .inl _ => .pop i fun
      | none => .inr ()
      | some x => .inl (.inr (x,false))
    | .inr (x,false) => .act (.inl (.inr (x,true))) .stay (first raw x)
    | .inr (x,true) => .act (.inl (.inl ())) .stay (second raw x)⟩

theorem write_one (raw : Bool) (x : Symbol) (xs : List Symbol) (h : Head) (out : List Bool) :
    Trace (write i raw).machine 3
      (Block.state (.inl (write i raw).entry) ⟨h,loaded i (x::xs),out⟩)
      (Block.state (.inl (write i raw).entry)
        ⟨h,loaded i xs,(send raw x).reverse ++ out⟩) := by
  refine .cons rfl ?_
  simp only [GreedyRun.Stacks.Machine.step,write,Block.machine,Block.state,Head.move,Op.map,
    loaded_here,loaded_update,List.tail_cons,List.head?_cons,send]
  cases raw <;> cases x <;> exact .cons rfl (.cons rfl (.nil _))

theorem write_run (raw : Bool) (xs : List Symbol) (h : Head) (out : List Bool) :
    (write i raw).Run (3*xs.length+1) ⟨h,loaded i xs,out⟩ ()
      ⟨h,blank k,(xs.bind (send raw)).reverse ++ out⟩ := by
  induction xs generalizing out with
  | nil =>
    refine Trace.cons rfl ?_
    simp only [GreedyRun.Stacks.Machine.step,write,Block.machine,Block.state,Head.move,Op.map,
      loaded_here,loaded_update,List.tail_nil,List.head?_nil,List.nil_bind,List.reverse_nil,
      List.nil_append]
    rw [loaded_empty]
    exact .nil _
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1 = 3+(3*xs.length+1) by omega,
      List.cons_bind,List.reverse_append,List.append_assoc]
    exact (write_one i raw x xs h out).append (ih _)

theorem structured (xs : List Symbol) : xs.bind (send false) = encodeBits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_bind,ih,encodeBits]; cases x <;> rfl

theorem plain_bits (xs : List Bool) :
    (encode (.seq .bit) xs).bind (send true) = xs := by
  have hh : (sequenceBits xs).bind (send true) = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [show sequenceBits (b::xs) = encode .bit b ++ sequenceBits xs from rfl,
        List.append_bind,ih]
      cases b <;> rfl
  change (Symbol.openTree :: sequenceBits xs ++ [Symbol.closeTree]).bind (send true) = _
  rw [List.append_bind,List.cons_bind,hh]; simp [send,first,second]

end Grid.FiniteLower.Port
