import Grid.FiniteLowerSelect

/-! Inspect a bracketed option. Its empty case supplies a fixed
inhabitant of the represented type. Its present case returns the child
tree and an explicit true flag. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun
open Block (Run sequence_run state pop push clear flip moveAll pop_write push_write put)

def defaultValue : {α : Type} → Data α → α
  | _,.num => 0
  | _,.bit => false
  | _,.pair d e => (defaultValue d,defaultValue e)
  | _,.seq _ => []
  | _,.opt _ => none

private def tag : Option Symbol → Unit ⊕ Unit
  | some .openTree => .inr ()
  | _ => .inl ()

private def inspectOpt : Block 4 (Unit ⊕ Unit) :=
  (pop 0).sequence ((Block.peek 0).result tag)

private def noValue (packet : List Symbol) : Block 4 Unit := (clear 0).sequence (put 1 packet)

private def yesValue : Block 4 Unit :=
  (((push 1 .closeTree).sequence (splitter.take 1)).sequence (clear 0)).sequence
    (put 1 [.openTree,.openTree,.one,.closeTree])

def optionCode (packet : List Symbol) : Block 4 Unit :=
  inspectOpt.branch (noValue packet) yesValue

def Implementation.optionInfo {α : Type} [a : Data α] : Implementation (fun z : Option α =>
    (z.isSome,z.getD (defaultValue a))) where
  extra := 2
  code := optionCode (encode (.pair .bit a) (false,defaultValue a))
  factor := 5*coefficient (.opt a)+(encode (.pair .bit a) (false,defaultValue a)).length+14
  exponent := 1
  runs := by
    intro z h out
    rw [bank4_begin,bank4_end]
    cases z with
    | none =>
      let payload := encode (.pair .bit a) (false,defaultValue a)
      have H := pop_write 0 (bank4 h out [.openTree,.closeTree] [] [] [])
      simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at H
      have I := Block.result_run _ tag (Block.peek_cons 0 (bank4 h out [.closeTree] [] [] []) .closeTree [] rfl)
      have J := Block.clear_run 0 (bank4 h out [.closeTree] [] [] [])
      simp only [bank4_read0,bank4_write0] at J
      have K := Block.put_run 1 payload (bank4 h out [] [] [] [])
      simp only [bank4_read1,bank4_write1,List.append_nil] at K
      have T := Block.branch_left inspectOpt (noValue payload) yesValue (sequence_run _ _ H I) (sequence_run _ _ J K)
      refine ⟨3+(2+(payload.length+1)),?_,T⟩
      simp only [pow_one]
      apply linearClock (.opt a) none 5 (payload.length+14)
      omega
    | some x =>
      let tx := encode a x
      let payload := encode (.pair .bit a) (false,defaultValue a)
      have H := pop_write 0 (bank4 h out (.openTree::(tx++[.closeTree])) [] [] [])
      simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at H
      have I : ((Block.peek 0).result tag).Run 2 (bank4 h out (tx++[.closeTree]) [] [] []) (.inr ())
          (bank4 h out (tx++[.closeTree]) [] [] []) := by
        obtain ⟨w,_,hw⟩ := encode_tree a x
        have E : tx = enclose w := hw
        rw [E]
        simpa only [enclose,List.cons_append] using Block.result_run _ tag
          (Block.peek_cons 0 (bank4 h out ((enclose w)++[Symbol.closeTree]) [] [] []) .openTree
            ((w++[Symbol.closeTree])++[Symbol.closeTree]) (by simp [enclose,List.cons_append]))
      have J := push_write 1 .closeTree (bank4 h out (tx++[.closeTree]) [] [] [])
      simp only [bank4_read1,bank4_write1] at J
      obtain ⟨n,hn,K⟩ := splitter_take a h out x [.closeTree] [.closeTree]
      have L := Block.clear_run 0 (bank4 h out [.closeTree] (tx++[.closeTree]) [] [])
      simp only [bank4_read0,bank4_write0] at L
      have M := Block.put_run 1 [.openTree,.openTree,.one,.closeTree]
        (bank4 h out [] (tx++[.closeTree]) [] [])
      simp only [bank4_read1,bank4_write1] at M
      have T := Block.branch_right inspectOpt (noValue payload) yesValue (sequence_run _ _ H I)
        (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ J K) L) M)
      refine ⟨3+(1+n+2+5),?_,?_⟩
      · simp only [pow_one]
        apply linearClock (.opt a) (some x) 5 (payload.length+14)
        simp only [encode,enclose_length]
        omega
      · simpa only [optionCode,encode,enclose,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using T

end Grid.FiniteLower
