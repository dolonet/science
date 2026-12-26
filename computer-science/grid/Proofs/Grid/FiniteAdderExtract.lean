import Grid.FiniteAdderPrefix
import Grid.FiniteAdderCanonical

/-! Read the two bracketed operands into separate little-endian
stacks. Operand 0 is consumed and the scratch track is empty after
the second transfer. -/
namespace Grid.FiniteAdder
open FiniteLower ApproxRun

abbrev stacks := 5
abbrev source : Fin stacks := 0
abbrev target : Fin stacks := 1
abbrev left : Fin stacks := 2
abbrev work : Fin stacks := 3
abbrev right : Fin stacks := 4

def frame (h : Head) (out : List Bool) (a b c d e : List Symbol) : Ports stacks :=
  ⟨h,fun j => match j.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e,out⟩

@[simp] theorem source_frame (h : Head) (o : List Bool) (a b c d e : List Symbol) :
    (frame h o a b c d e).stack source = a := rfl
@[simp] theorem target_frame (h : Head) (o : List Bool) (a b c d e : List Symbol) :
    (frame h o a b c d e).stack target = b := rfl
@[simp] theorem left_frame (h : Head) (o : List Bool) (a b c d e : List Symbol) :
    (frame h o a b c d e).stack left = c := rfl
@[simp] theorem work_frame (h : Head) (o : List Bool) (a b c d e : List Symbol) :
    (frame h o a b c d e).stack work = d := rfl
@[simp] theorem right_frame (h : Head) (o : List Bool) (a b c d e : List Symbol) :
    (frame h o a b c d e).stack right = e := rfl

@[simp] theorem write_source (h : Head) (o : List Bool) (a b c d e z : List Symbol) :
    (frame h o a b c d e).write source z = frame h o z b c d e := by
  unfold Ports.write frame
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] theorem write_target (h : Head) (o : List Bool) (a b c d e z : List Symbol) :
    (frame h o a b c d e).write target z = frame h o a z c d e := by
  unfold Ports.write frame
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] theorem write_left (h : Head) (o : List Bool) (a b c d e z : List Symbol) :
    (frame h o a b c d e).write left z = frame h o a b z d e := by
  unfold Ports.write frame
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] theorem write_work (h : Head) (o : List Bool) (a b c d e z : List Symbol) :
    (frame h o a b c d e).write work z = frame h o a b c z e := by
  unfold Ports.write frame
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] theorem write_right (h : Head) (o : List Bool) (a b c d e z : List Symbol) :
    (frame h o a b c d e).write right z = frame h o a b c d z := by
  unfold Ports.write frame
  congr 1
  funext j
  fin_cases j <;> rfl

def skip (i : Fin stacks) : Block stacks Unit := (Block.pop i).result (fun _ => ())

theorem skip_run (i : Fin stacks) (s : Ports stacks) :
    (skip i).Run 1 s () (s.write i (s.stack i).tail) :=
  Block.result_run (Block.pop i) (fun _ => ()) (Block.pop_run i s)

def secondWord (b : List Bool) : List Symbol :=
  .openTree::(symbols b++[.closeTree,.closeTree])

def rawPair (a b : List Bool) : List Symbol :=
  .openTree::.openTree::(symbols a ++ .closeTree::secondWord b)

theorem encode_pair (a b : ℕ) :
    encode (.pair .num .num) (a,b) = rawPair (BudgetVerify.checkedDigits a) (BudgetVerify.checkedDigits b) := by
  simp only [encode,enclose,rawPair,secondWord,symbols,List.append_assoc,List.cons_append,List.singleton_append]
  rfl

def begin (h : Head) (out : List Bool) (a b : ℕ) : Ports stacks :=
  ⟨h,Function.update (fun _ => []) 0 (encode (.pair .num .num) (a,b)),out⟩

theorem begin_frame (h : Head) (out : List Bool) (a b : ℕ) :
    begin h out a b =
      frame h out (rawPair (BudgetVerify.checkedDigits a) (BudgetVerify.checkedDigits b)) [] [] [] [] := by
  rw [begin,encode_pair]
  congr 1
  funext j
  fin_cases j <;> rfl

def unpack : Block stacks Unit :=
  ((((((skip source).sequence (skip source)).sequence (Prefix.take source work)).sequence
    (Block.flip work left)).sequence (skip source)).sequence (Prefix.take source work)).sequence
    ((Block.flip work right).sequence (skip source))

theorem unpack_run (h : Head) (o : List Bool) (a b : List Bool) :
    unpack.Run (4*(a.length+b.length)+8) (frame h o (rawPair a b) [] [] [] []) ()
      (frame h o [] [] (symbols a) [] (symbols b)) := by
  let A := symbols a
  let B := symbols b
  let p := A ++ Symbol.closeTree::secondWord b
  have H₀ : (skip source).Run 1 (frame h o (rawPair a b) [] [] [] []) ()
      (frame h o (.openTree::p) [] [] [] []) := by
    simpa only [source_frame,rawPair,List.tail_cons,write_source,p,A] using
      skip_run source (frame h o (rawPair a b) [] [] [] [])
  have H₁ : (skip source).Run 1 (frame h o (.openTree::p) [] [] [] []) ()
      (frame h o p [] [] [] []) := by
    simpa only [source_frame,List.tail_cons,write_source] using skip_run source (frame h o (.openTree::p) [] [] [] [])
  have H₂ := Prefix.take_run (i:=source) (j:=work) (by decide)
    (frame h o p [] [] [] []) A (secondWord b) rfl (Prefix.symbols_not_closed a)
  have H₂' : (Prefix.take source work).Run (2*a.length+1) (frame h o p [] [] [] []) ()
      (frame h o (secondWord b) [] [] A.reverse []) := by
    simpa only [A,symbols,List.length_map,write_source,write_work,work_frame,List.append_nil] using H₂
  have H₃ : (Block.flip work left).Run (2*a.length+1) (frame h o (secondWord b) [] [] A.reverse []) ()
      (frame h o (secondWord b) [] A [] []) := by
    simpa only [work_frame,left_frame,write_work,write_left,List.reverse_reverse,List.append_nil,List.length_reverse,
      A,symbols,List.length_map] using (Block.flip_run (i:=work) (j:=left) (by decide) (frame h o (secondWord b) [] [] A.reverse []))
  have H₄ : (skip source).Run 1 (frame h o (secondWord b) [] A [] []) ()
      (frame h o (B++[.closeTree,.closeTree]) [] A [] []) := by
    simpa only [secondWord,B,source_frame,List.tail_cons,write_source] using
      skip_run source (frame h o (secondWord b) [] A [] [])
  have H₅ := Prefix.take_run (i:=source) (j:=work) (by decide)
    (frame h o (B++[Symbol.closeTree,Symbol.closeTree]) [] A [] []) B [Symbol.closeTree] rfl (Prefix.symbols_not_closed b)
  have H₅' : (Prefix.take source work).Run (2*b.length+1) (frame h o (B++[.closeTree,.closeTree]) [] A [] []) ()
      (frame h o [.closeTree] [] A B.reverse []) := by
    simpa only [B,symbols,List.length_map,work_frame,write_work,write_source,List.append_nil] using H₅
  have H₆ : (Block.flip work right).Run (2*b.length+1) (frame h o [.closeTree] [] A B.reverse []) ()
      (frame h o [.closeTree] [] A [] B) := by
    simpa only [work_frame,right_frame,write_work,write_right,List.reverse_reverse,List.append_nil,List.length_reverse,
      B,symbols,List.length_map] using (Block.flip_run (i:=work) (j:=right) (by decide) (frame h o [.closeTree] [] A B.reverse []))
  have H₇ : (skip source).Run 1 (frame h o [.closeTree] [] A [] B) ()
      (frame h o [] [] A [] B) := by
    simpa only [source_frame,List.tail_cons,write_source] using skip_run source (frame h o [.closeTree] [] A [] B)
  have H := Block.sequence_run _ _ (Block.sequence_run _ _ (Block.sequence_run _ _
    (Block.sequence_run _ _ (Block.sequence_run _ _ (Block.sequence_run _ _ H₀ H₁) H₂') H₃) H₄) H₅')
    (Block.sequence_run _ _ H₆ H₇)
  have E : 1+1+(2*a.length+1)+(2*a.length+1)+1+(2*b.length+1)+(2*b.length+1+1) =
      4*(a.length+b.length)+8 := by omega
  rw [E] at H
  exact H

end Grid.FiniteAdder
