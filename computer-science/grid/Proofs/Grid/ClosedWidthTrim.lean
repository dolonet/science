import Grid.ClosedRuler

/-! Move the source and ruler heads together past leading zero
digits. The first chosen cell is a set bit of the source word. -/
namespace Grid.Closed.Macro
open Code

def pairLeft (i j : Fin r) : Code r := move (.work i) .left ≫ₛ move (.work j) .left

def trimHigh (i j : Fin r) : Code r :=
  .repeatWhile (.and (.not (.first (.work i))) (.not (.bit (.work i)))) (pairLeft i j)

theorem pair_left_eval (s : Store r) {i j : Fin r} (hne : i ≠ j) (a b : Tape) :
    Eval (pairLeft i j) ((s.setHead (.work i) a).setHead (.work j) b) []
      ((s.setHead (.work i) a.leftStep).setHead (.work j) b.leftStep) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  have he := move_eval ((s.setHead (.work i) a).setHead (.work j) b) (.work i) .left
  rw [Store.get_setHead_other _ _ _ _ hn] at he
  simp only [Store.get_setHead,Side.move] at he
  rw [Store.setHead_comm _ (.work j) (.work i) _ _ hn.symm,Store.setHead_setHead] at he
  have hf := move_eval ((s.setHead (.work i) a.leftStep).setHead (.work j) b) (.work j) .left
  simp only [Store.get_setHead,Side.move,Store.setHead_setHead] at hf
  exact he.seq hf

private theorem already_set (s : Store r) {i j : Fin r} (hne : i ≠ j)
    (low upper : List Bool) (t : Tape) :
    Eval (trimHigh i j) ((s.setHead (.work i) ⟨low,true::upper⟩).setHead (.work j) t) []
      ((s.setHead (.work i) ⟨low,true::upper⟩).setHead (.work j) t) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  apply Eval.stop
  simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.bit]

private theorem repeat_pad (n : ℕ) (b : Bool) (tail : List Bool) :
    List.replicate (n+1) b ++ tail = List.replicate n b ++ b::tail := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

theorem trim_zeros (s : Store r) {i j : Fin r} (hne : i ≠ j) (low upper high : List Bool) (n k : ℕ) :
    Eval (trimHigh i j)
      ((s.setHead (.work i) ⟨List.replicate n false ++ true::low,false::upper⟩).setHead
        (.work j) ⟨List.replicate (n+1+k) false,high⟩) []
      ((s.setHead (.work i) ⟨low,true::(List.replicate (n+1) false ++ upper)⟩).setHead
        (.work j) ⟨List.replicate k false,List.replicate (n+1) false ++ high⟩) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  induction n generalizing upper high with
  | zero =>
    have hL : 0+1+k = k+1 := by omega
    rw [hL]
    let a : Tape := ⟨true::low,false::upper⟩
    let b : Tape := ⟨false::List.replicate k false,high⟩
    have H := pair_left_eval s hne a b
    change Eval (trimHigh i j) ((s.setHead (.work i) a).setHead (.work j) b) []
      ((s.setHead (.work i) a.leftStep).setHead (.work j) b.leftStep)
    refine Eval.again ?_ H (already_set s hne _ _ _)
    simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.first,Tape.bit,a]
  | succ n ih =>
    let a : Tape := ⟨false::(List.replicate n false ++ true::low),false::upper⟩
    let b : Tape := ⟨false::List.replicate (n+1+k) false,high⟩
    rw [show (n+1)+1+k = (n+1+k)+1 by omega]
    have H := pair_left_eval s hne a b
    change Eval (trimHigh i j) ((s.setHead (.work i) a).setHead (.work j) b) [] _
    refine Eval.again ?_ H ?_
    · simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.first,Tape.bit,a]
    · simpa only [repeat_pad (n+1) false upper,repeat_pad (n+1) false high] using ih (false::upper) (false::high)

end Grid.Closed.Macro
