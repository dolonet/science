import Grid.FiniteLowerLists

/-! Inspect a bracketed list after its opening symbol. A closing
symbol means the empty list. An opening symbol begins the first child. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun
open Block (Run sequence_run state pop push clear flip moveAll pop_write push_write put)

private def nilBranch : Block 4 Unit :=
  (clear 0).sequence (put 1 [.openTree,.closeTree])

private def consBranch : Block 4 Unit :=
  (((((splitter.takeReverse.sequence (put 1 [.closeTree,.closeTree])).sequence (moveAll 0 3 1)).sequence
    (push 1 .openTree)).sequence (flip 2 1)).sequence (put 1 [.openTree,.openTree]))

private def classify : Option Symbol → Unit ⊕ Unit
  | some .openTree => .inr ()
  | _ => .inl ()

def unconsCode : Block 4 Unit :=
  ((pop 0).sequence ((Block.peek 0).result classify)).branch nilBranch consBranch

private theorem inspect_nil (h : Head) (out : List Bool) :
    (((pop 0).sequence ((Block.peek 0).result classify))).Run 3
      (bank4 h out [.openTree,.closeTree] [] [] []) (.inl ()) (bank4 h out [.closeTree] [] [] []) := by
  let s := bank4 h out [.closeTree] [] [] []
  have H := pop_write 0 (bank4 h out [.openTree,.closeTree] [] [] [])
  simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at H
  have I := Block.result_run _ classify (Block.peek_cons 0 s .closeTree [] rfl)
  exact sequence_run _ _ H I

private theorem inspect_cons (h : Head) (out : List Bool) (x : List Symbol) :
    (((pop 0).sequence ((Block.peek 0).result classify))).Run 3
      (bank4 h out (.openTree::.openTree::x) [] [] []) (.inr ()) (bank4 h out (.openTree::x) [] [] []) := by
  let s := bank4 h out (.openTree::x) [] [] []
  have H := pop_write 0 (bank4 h out (.openTree::.openTree::x) [] [] [])
  simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at H
  have I := Block.result_run _ classify (Block.peek_cons 0 s .openTree x rfl)
  exact sequence_run _ _ H I

def Implementation.uncons {α : Type} [a : Data α] : Implementation (fun xs : List α =>
    match xs with | [] => none | x::xs => some (x,xs)) where
  extra := 2
  code := unconsCode
  factor := 5*coefficient (.seq a)+16
  exponent := 1
  runs := by
    intro xs h out
    rw [bank4_begin,bank4_end]
    cases xs with
    | nil =>
      have H := inspect_nil h out
      have I := Block.clear_run 0 (bank4 h out [.closeTree] [] [] [])
      have J := Block.put_run 1 [.openTree,.closeTree] (bank4 h out [] [] [] [])
      simp only [bank4_read0,bank4_write0] at I
      simp only [bank4_read1,bank4_write1,List.append_nil] at J
      have T := Block.branch_left _ nilBranch consBranch H (sequence_run _ _ I J)
      refine ⟨8,?_,T⟩
      simp only [pow_one]
      exact linearClock (.seq a) [] 5 16 8 (by omega)
    | cons x xs =>
      let tx := encode a x
      let tail := (xs.bind (encode a))++[Symbol.closeTree]
      have H : (((pop 0).sequence ((Block.peek 0).result classify))).Run 3
          (bank4 h out (Symbol.openTree::(tx++tail)) [] [] []) (.inr ()) (bank4 h out (tx++tail) [] [] []) := by
        obtain ⟨w,_,hw⟩ := encode_tree a x
        have ht : tx = enclose w := hw
        rw [ht]
        simpa only [enclose,List.cons_append] using inspect_cons h out ((w++[.closeTree])++tail)
      obtain ⟨n,hn,I⟩ := splitter_reverse a h out x tail []
      have J := Block.put_run 1 [.closeTree,.closeTree] (bank4 h out tail [] tx.reverse [])
      simp only [bank4_read1,bank4_write1,List.append_nil] at J
      have K := Block.moveAll_distinct (src:=0) (tmp:=3) (dest:=1) (by decide) (by decide) (by decide)
        (bank4 h out tail [.closeTree,.closeTree] tx.reverse []) rfl
      simp only [bank4_read0,bank4_read1,bank4_write0,bank4_write1] at K
      have L := push_write 1 .openTree (bank4 h out [] (tail++[.closeTree,.closeTree]) tx.reverse [])
      simp only [bank4_read1,bank4_write1] at L
      have M := Block.flip_run (i:=2) (j:=1) (by decide)
        (bank4 h out [] (.openTree::(tail++[.closeTree,.closeTree])) tx.reverse [])
      simp only [bank4_read1,bank4_read2,bank4_write1,bank4_write2,List.reverse_reverse,List.length_reverse] at M
      have N := Block.put_run 1 [.openTree,.openTree]
        (bank4 h out [] (tx++(.openTree::(tail++[.closeTree,.closeTree]))) [] [])
      simp only [bank4_read1,bank4_write1] at N
      have T := Block.branch_right _ nilBranch consBranch H
        (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ I J) K) L) M) N)
      refine ⟨3+(n+3+(4*tail.length+2)+1+(2*tx.length+1)+3),?_,?_⟩
      · simp only [pow_one]
        apply linearClock (.seq a) (x::xs) 5 16
        change n ≤ 3*tx.length at hn
        have hs : (encode (.seq a) (x::xs)).length = tx.length+tail.length+1 := by
          simp only [encode,enclose_length,List.bind,List.map_cons,List.join_cons,List.length_append,tail,tx,
            List.length_singleton]
          omega
        rw [hs]
        omega
      · simpa only [unconsCode,consBranch,encode,enclose,List.bind,List.map_cons,List.join_cons,
          List.cons_append,List.append_assoc,List.singleton_append,List.nil_append,tx,tail] using T

end Grid.FiniteLower
