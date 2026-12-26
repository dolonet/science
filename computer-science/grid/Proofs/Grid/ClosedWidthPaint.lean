import Grid.ClosedWidthTrim
import Grid.ClosedSeqView

/-! After the high bit is located, mark it and every lower cell.
The two heads are restored to the starts of their respective words. -/
namespace Grid.Closed.Macro
open Code

def paintLow (i j : Fin r) : Code r :=
  put j true ≫ₛ .repeatWhile (.not (.first (.work i))) (move (.work i) .left ≫ₛ move (.work j) .left ≫ₛ put j true)

private theorem paint_loop (s : Store r) {i j : Fin r} (hne : i ≠ j) (stack rest high : List Bool) :
    Eval (.repeatWhile (.not (.first (.work i))) (move (.work i) .left ≫ₛ move (.work j) .left ≫ₛ put j true))
      ((s.setHead (.work i) ⟨stack,rest⟩).setHead (.work j) ⟨List.replicate stack.length false,high⟩) []
      ((s.setHead (.work i) (.start (stack.reverse++rest))).setHead
        (.work j) (.start (List.replicate stack.length true ++ high))) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  induction stack generalizing rest high with
  | nil =>
    apply Eval.stop
    simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.first]
  | cons b tail ih =>
    let a : Tape := ⟨b::tail,rest⟩
    let d : Tape := ⟨false::List.replicate tail.length false,high⟩
    have H := pair_left_eval s hne a d
    have hP := put_eval ((s.setHead (.work i) a.leftStep).setHead (.work j) d.leftStep) j true
    simp only [Store.work_setHead_work,Store.setHead_setHead,a,d,Tape.leftStep,Tape.put] at hP
    have rep (n : ℕ) (u : List Bool) : List.replicate (n+1) true ++ u = List.replicate n true ++ true::u := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (List.cons true) ih
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,rep]
    obtain ⟨_,hLeft,hRight⟩ := H.seq_empty
    refine Eval.again ?_ (hLeft.seq (hRight.seq hP)) (ih (b::rest) (true::high))
    simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.first,a]

theorem paintLow_eval (s : Store r) {i j : Fin r} (hne : i ≠ j) (stack rest high : List Bool) (b : Bool) :
    Eval (paintLow i j) ((s.setHead (.work i) ⟨stack,rest⟩).setHead
        (.work j) ⟨List.replicate stack.length false,b::high⟩) []
      ((s.setHead (.work i) (.start (stack.reverse++rest))).setHead
        (.work j) (.start (List.replicate (stack.length+1) true ++ high))) := by
  have hP := put_eval ((s.setHead (.work i) ⟨stack,rest⟩).setHead
    (.work j) ⟨List.replicate stack.length false,b::high⟩) j true
  simp only [Store.work_setHead_work,Store.setHead_setHead,Tape.put] at hP
  have rep (n : ℕ) : List.replicate (n+1) true ++ high = List.replicate n true ++ true::high := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons true) ih
  rw [rep]
  exact hP.seq (paint_loop s hne stack rest (true::high))

private theorem trim_set (s : Store r) {i j : Fin r} (hne : i ≠ j) (lo high : List Bool) (d : Tape) :
    Eval (trimHigh i j) ((s.setHead (.work i) ⟨lo,true::high⟩).setHead (.work j) d) []
      ((s.setHead (.work i) ⟨lo,true::high⟩).setHead (.work j) d) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  exact Eval.stop (by simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.bit])

private theorem rep_end (n : ℕ) (b : Bool) : List.replicate n b ++ [b] = b::List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

theorem markWidth_eval (s : Store r) {i j : Fin r} (hne : i ≠ j) (low initial : List Bool) (high : ℕ)
    (hLen : initial.length = low.length+1+high) :
    Eval (markWidth i j)
      ((s.setHead (.work i) (.start (low++true::List.replicate high false))).setHead
        (.work j) (.start initial)) []
      ((s.setHead (.work i) (.start (low++true::List.replicate high false))).setHead
        (.work j) (.start (List.replicate (low.length+1) true ++ List.replicate high false))) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  let src := low++true::List.replicate high false
  let dst := List.replicate initial.length false
  have hZ := erase_eval (s.setHead (.work i) (.start src)) j initial
  have hA := advance_eval ((s.setHead (.work i) (.start src)).setHead (.work j) (.start dst)) (.work i)
  simp only [Store.get_setHead_other _ _ _ _ hn,Store.get_setHead,Tape.start_bits] at hA
  rw [Store.setHead_comm _ (.work j) (.work i) _ _ hn.symm,Store.setHead_setHead] at hA
  have hB := advance_eval ((s.setHead (.work i) ⟨src.reverse,[]⟩).setHead (.work j) (.start dst)) (.work j)
  simp only [Store.get_setHead,Tape.start_bits,Store.setHead_setHead] at hB
  have hE := pair_left_eval s hne ⟨src.reverse,[]⟩ ⟨dst.reverse,[]⟩
  have hR : src.reverse = List.replicate high false ++ true::low.reverse := by simp [src,List.reverse_append]
  have hD : dst.reverse = List.replicate (low.length+1+high) false := by simp only [dst,List.reverse_replicate,hLen]
  rw [hR,hD] at hE
  have hTail : Eval (pairLeft i j ≫ₛ trimHigh i j ≫ₛ paintLow i j)
      ((s.setHead (.work i) ⟨src.reverse,[]⟩).setHead (.work j) ⟨dst.reverse,[]⟩) []
      ((s.setHead (.work i) (.start src)).setHead (.work j)
        (.start (List.replicate (low.length+1) true ++ List.replicate high false))) := by
    rw [hR,hD]
    have hPaint := paintLow_eval s hne low.reverse (true::List.replicate high false) (List.replicate high false) false
    simp only [List.length_reverse,List.reverse_reverse] at hPaint
    cases high with
    | zero =>
      have hStop := trim_set s hne low.reverse [] ⟨List.replicate low.length false,[false]⟩
      exact hE.seq (hStop.seq hPaint)
    | succ high =>
      have hl : low.length+1+(high+1) = ((high+1)+low.length)+1 := by omega
      rw [hl] at hE ⊢
      have ht := trim_zeros s hne low.reverse [] [false] high low.length
      simp only [List.append_nil,List.length_reverse] at ht
      rw [rep_end] at ht
      exact hE.seq (ht.seq hPaint)
  obtain ⟨_,hMove,hRest⟩ := hTail.seq_empty
  obtain ⟨_,hLeft,hRight⟩ := hMove.seq_empty
  exact hZ.seq (hA.seq (hB.seq (hLeft.seq (hRight.seq hRest))))

end Grid.Closed.Macro
