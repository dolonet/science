import Grid.SingleBlockInput

/-! Consume the backwards one-separator stream, wrapping each digit
in an ordinary Boolean tree. The first pass reaches the separator;
the second pass reaches the bottom of the remaining stack. -/
namespace Grid.SingleBlock
open FiniteLower ApproxRun GreedyRun.Control
open FiniteProgram (Data)
open GreedyRun.Stacks (Trace)
open Block (Run sequence_run state)

def pairBank (h : Head) (out : Bits) (a b : List Symbol) : Ports 2 :=
  ⟨h,Fin.cases a (fun _ => b),out⟩

@[simp] theorem pair_read0 (h : Head) (out : Bits) (a b : List Symbol) :
    (pairBank h out a b).stack 0 = a := rfl
@[simp] theorem pair_read1 (h : Head) (out : Bits) (a b : List Symbol) :
    (pairBank h out a b).stack 1 = b := rfl

@[simp] theorem pair_write0 (h : Head) (out : Bits) (a b c : List Symbol) :
    (pairBank h out a b).write 0 c = pairBank h out c b := by
  unfold pairBank Ports.write
  congr 1
  funext i
  fin_cases i <;> rfl

@[simp] theorem pair_write1 (h : Head) (out : Bits) (a b c : List Symbol) :
    (pairBank h out a b).write 1 c = pairBank h out a c := by
  unfold pairBank Ports.write
  congr 1
  funext i
  fin_cases i <;> rfl

private abbrev Label := Option (Fin 3 × Bool)

private def step : Block 2 (Option Unit) where
  Label := Label
  labels := inferInstance
  entry := none
  next := fun q _ => match q with
    | none => .pop 1 (fun
      | some .zero => .inl (some (0,false))
      | some .one => .inl (some (0,true))
      | _ => .inr (some ()))
    | some (i,b) => match i.val with
      | 0 => .push 0 .closeTree (.inl (some (1,b)))
      | 1 => .push 0 (Symbol.digit b) (.inl (some (2,b)))
      | _ => .push 0 .openTree (.inr none)

private theorem next (h : Head) (out : Bits) (a : Bool) (w r : List Symbol) :
    step.Run 4 (pairBank h out r (Symbol.digit a::w)) none
      (pairBank h out (encode .bit a++r) w) := by
  have H := step.one_pop (pairBank h out r (Symbol.digit a::w)) none 1
    (fun | some .zero => .inl (some (0,false)) | some .one => .inl (some (0,true)) | _ => .inr (some ())) rfl
  simp only [pair_read1,pair_write1,List.head?_cons,List.tail_cons] at H
  have H' : Trace step.machine 1
      (state (.inl none) (pairBank h out r (Symbol.digit a::w)))
      (state (.inl (some (0,a))) (pairBank h out r w)) := by
    cases a <;> exact H
  have A := step.one_push (pairBank h out r w) (some (0,a)) 0 .closeTree (.inl (some (1,a))) rfl
  have B := step.one_push (pairBank h out (.closeTree::r) w) (some (1,a)) 0 (Symbol.digit a)
    (.inl (some (2,a))) rfl
  have C := step.one_push (pairBank h out (Symbol.digit a::.closeTree::r) w) (some (2,a)) 0
    .openTree (.inr none) rfl
  simp only [pair_read0,pair_write0] at A B C
  exact ((H'.append A).append B).append C

def collect : Block 2 Unit := step.cycle

private theorem collect_to (h : Head) (out : Bits) (xs : Bits) (r s t : List Symbol)
    (ht : step.Run 1 (pairBank h out r s) (some ()) (pairBank h out r t))
    (hf : ∀ r', step.Run 1 (pairBank h out r' s) (some ()) (pairBank h out r' t)) :
    collect.Run (4*xs.length+1) (pairBank h out r (xs.map Symbol.digit++s)) ()
        (pairBank h out (xs.reverse.bind (encode .bit)++r) t) := by
  induction xs generalizing r with
  | nil => exact Block.cycle_stop _ ht
  | cons a xs ih =>
    have H := next h out a (xs.map Symbol.digit++s) r
    have H' := Block.cycle_more _ H (ih (encode .bit a++r) (hf (encode .bit a++r)))
    rw [show 4*(a::xs).length+1 = 4+(4*xs.length+1) by simp; omega]
    rw [List.reverse_cons,List.append_bind]
    simpa only [collect,List.bind,List.map_singleton,List.join_cons,List.join_nil,List.append_nil,
      List.append_assoc,List.map_cons,List.cons_append] using H'

theorem collect_separator (h : Head) (out : Bits) (xs : Bits) (r t : List Symbol) :
    collect.Run (4*xs.length+1) (pairBank h out r (xs.map Symbol.digit++Symbol.openTree::t)) ()
      (pairBank h out (xs.reverse.bind (encode .bit)++r) t) := by
  have hf (v : List Symbol) :
      step.Run 1 (pairBank h out v (.openTree::t)) (some ()) (pairBank h out v t) := by
    simpa only [pair_read1,pair_write1,List.head?_cons,List.tail_cons] using step.one_pop
      (pairBank h out v (.openTree::t)) none 1
      (fun | some .zero => .inl (some (0,false)) | some .one => .inl (some (0,true)) | _ => .inr (some ())) rfl
  exact collect_to h out xs r _ _ (hf r) hf

theorem collect_bottom (h : Head) (out : Bits) (xs : Bits) (r : List Symbol) :
    collect.Run (4*xs.length+1) (pairBank h out r (xs.map Symbol.digit)) ()
      (pairBank h out (xs.reverse.bind (encode .bit)++r) []) := by
  have hf (v : List Symbol) :
      step.Run 1 (pairBank h out v []) (some ()) (pairBank h out v []) := by
    simpa only [pair_read1,pair_write1,List.head?_nil,List.tail_nil] using step.one_pop
      (pairBank h out v []) none 1
      (fun | some .zero => .inl (some (0,false)) | some .one => .inl (some (0,true)) | _ => .inr (some ())) rfl
  simpa only [List.append_nil] using collect_to h out xs r [] [] (hf r) hf

def preparePair : Block 2 Unit :=
  ((((Block.put 0 [.closeTree,.closeTree]).sequence collect).sequence
    (Block.put 0 [.closeTree,.openTree])).sequence collect).sequence (Block.put 0 [.openTree,.openTree])

theorem preparePair_run (x w : Bits) (h : Head) (out : Bits) :
    preparePair.Run (4*(x.length+w.length)+11)
      (pairBank h out [] (stagedWord x w)) ()
      (pairBank h out (encode (.pair (.seq .bit) (.seq .bit)) (x,w)) []) := by
  let cx := x.bind (encode .bit)
  let cw := w.bind (encode .bit)
  let dx := (x.map Symbol.digit).reverse
  let dw := (w.map Symbol.digit).reverse
  let close := Symbol.closeTree
  let openT := Symbol.openTree
  have hw : w.reverse.map Symbol.digit = dw := List.map_reverse ..
  have hx : x.reverse.map Symbol.digit = dx := List.map_reverse ..
  have hs : stagedWord x w = dw++openT::dx := by
    simp only [stagedWord,List.reverse_cons,List.reverse_append,List.reverse_singleton,List.singleton_append,List.append_assoc,dx,dw,openT]
  have A := Block.put_run 0 [close,close] (pairBank h out [] (stagedWord x w))
  simp only [pair_read0,pair_write0,List.append_nil,hs] at A
  have B := collect_separator h out w.reverse [close,close] dx
  rw [hw,List.reverse_reverse,List.length_reverse] at B
  have C := Block.put_run 0 [close,openT] (pairBank h out (cw++[close,close]) dx)
  simp only [pair_read0,pair_write0] at C
  have D := collect_bottom h out x.reverse ([close,openT]++(cw++[close,close]))
  rw [hx,List.reverse_reverse,List.length_reverse] at D
  have E := Block.put_run 0 [openT,openT] (pairBank h out (cx++([close,openT]++(cw++[close,close]))) [])
  simp only [pair_read0,pair_write0] at E
  have T := sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ A B) C) D) E
  convert T using 1
  · simp only [List.length_cons,List.length_nil]
    omega
  · exact congrArg (fun s => pairBank h out [] s) hs
  · simp only [encode,enclose,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append,cx,cw,close,openT]

end Grid.SingleBlock
