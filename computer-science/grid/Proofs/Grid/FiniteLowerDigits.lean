import Grid.FiniteLowerProjections

/-! Expand a canonical numeric word into a proper list of Boolean
trees. The pass reads digits until the existing word delimiter. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)
open Block (Run sequence_run state)

abbrev DigitsLabel := Option (Fin 3 × Bool)

private def digitsStep : Block 4 (Option Unit) where
  Label := DigitsLabel
  labels := inferInstance
  entry := none
  next := fun q _ => match q with
    | none => .pop 0 (fun
      | some .zero => .inl (some (0,false))
      | some .one => .inl (some (0,true))
      | _ => .inr (some ()))
    | some (i,b) => match i.val with
      | 0 => .push 2 .openTree (.inl (some (1,b)))
      | 1 => .push 2 (Symbol.digit b) (.inl (some (2,b)))
      | _ => .push 2 .closeTree (.inr none)

private theorem digits_stop (h : Head) (out : List Bool) (x ys : List Symbol) :
    digitsStep.Run 1 (bank4 h out (.closeTree::x) [] ys []) (some ()) (bank4 h out x [] ys []) := by
  simpa only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] using
    digitsStep.one_pop (bank4 h out (.closeTree::x) [] ys []) none 0
      (fun | some .zero => .inl (some (0,false)) | some .one => .inl (some (0,true)) | _ => .inr (some ())) rfl

private theorem digits_next (h : Head) (out : List Bool) (b : Bool) (x ys : List Symbol) :
    digitsStep.Run 4 (bank4 h out (Symbol.digit b::x) [] ys []) none
      (bank4 h out x [] ((encode .bit b).reverse++ys) []) := by
  have H := digitsStep.one_pop (bank4 h out (Symbol.digit b::x) [] ys []) none 0
    (fun | some .zero => .inl (some (0,false)) | some .one => .inl (some (0,true)) | _ => .inr (some ())) rfl
  simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at H
  have H' : Trace digitsStep.machine 1
      (state (.inl none) (bank4 h out (Symbol.digit b::x) [] ys []))
      (state (.inl (some (0,b))) (bank4 h out x [] ys [])) := by
    cases b <;> exact H
  have A := digitsStep.one_push (bank4 h out x [] ys []) (some (0,b)) 2 .openTree (.inl (some (1,b))) rfl
  have B := digitsStep.one_push (bank4 h out x [] (.openTree::ys) []) (some (1,b)) 2 (Symbol.digit b)
    (.inl (some (2,b))) rfl
  have C := digitsStep.one_push (bank4 h out x [] (Symbol.digit b::.openTree::ys) []) (some (2,b)) 2
    .closeTree (.inr none) rfl
  simp only [bank4_read2,bank4_write2] at A B C
  exact ((H'.append A).append B).append C

private theorem digits_iter (h : Head) (out : List Bool) (ds : List Bool) (ys : List Symbol) :
    digitsStep.cycle.Run (4*ds.length+1) (bank4 h out (ds.map Symbol.digit++[.closeTree]) [] ys []) ()
      (bank4 h out [] [] ((ds.bind (encode .bit)).reverse++ys) []) := by
  induction ds generalizing ys with
  | nil => exact Block.cycle_stop _ (digits_stop h out [] ys)
  | cons b ds ih =>
    have H := digits_next h out b (ds.map Symbol.digit++[.closeTree]) ys
    have H' := Block.cycle_more _ H (ih ((encode .bit b).reverse++ys))
    simpa only [List.map_cons,List.cons_append,List.bind,List.join_cons,List.reverse_append,
      List.append_assoc,show 4*(b::ds).length+1 = 4+(4*ds.length+1) by simp; omega] using H'

def digitsCode : Block 4 Unit :=
  ((((Block.pop 0).sequence (Block.push 2 .openTree)).sequence digitsStep.cycle).sequence
    (Block.push 2 .closeTree)).sequence (Block.flip 2 1)

def Implementation.digits : Implementation BudgetVerify.checkedDigits where
  extra := 2
  code := digitsCode
  factor := 11
  exponent := 1
  runs := by
    intro x h out
    rw [bank4_begin,bank4_end]
    let ds := BudgetVerify.checkedDigits x
    let l := ds.bind (encode .bit)
    have H := Block.pop_write 0 (bank4 h out (encode .num x) [] [] [])
    simp only [bank4_read0,bank4_write0,encode,enclose,List.head?_cons,List.tail_cons] at H
    have A := Block.push_write 2 .openTree (bank4 h out (ds.map Symbol.digit++[.closeTree]) [] [] [])
    have B := digits_iter h out ds [.openTree]
    change digitsStep.cycle.Run (4*ds.length+1) _ () (bank4 h out [] [] (l.reverse++[.openTree]) []) at B
    have C := Block.push_write 2 .closeTree (bank4 h out [] [] (l.reverse++[.openTree]) [])
    let s := bank4 h out [] [] (.closeTree::l.reverse++[.openTree]) []
    have D := Block.flip_run (i:=2) (j:=1) (by decide) s
    simp only [s,bank4_read1,bank4_read2,bank4_write1,bank4_write2,List.append_nil] at D
    simp only [bank4_read2,bank4_write2] at A C
    have T := sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ H A) B) C) D
    have lengthDigits (bs : List Bool) : (bs.bind (encode .bit)).length = 3*bs.length := by
      induction bs with
      | nil => rfl
      | cons a t ih =>
        change (encode .bit a ++ t.bind (encode .bit)).length = 3*(a::t).length
        rw [List.length_append,ih]
        change 3+3*t.length = 3*(t.length+1)
        omega
    have hl : l.length = 3*ds.length := lengthDigits ds
    have hn : ds.length = x.size := by
      simp only [ds,BudgetVerify.checkedDigits,List.length_map,List.length_finRange,BudgetVerify.binaryWidth_eq]
    refine ⟨1+1+(4*ds.length+1)+1+(2*(Symbol.closeTree::(l.reverse++[Symbol.openTree])).length+1),?_,?_⟩
    · simp only [pow_one,num_width,List.length_cons,List.length_append,List.length_reverse,List.length_singleton,List.length_nil]
      omega
    · simpa only [digitsCode,encode,enclose,List.reverse_cons,List.reverse_append,List.reverse_reverse,
        List.reverse_singleton,List.cons_append,List.singleton_append,List.append_assoc,List.nil_append] using T

end Grid.FiniteLower
