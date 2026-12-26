import Grid.ClosedFrameSemantics
import Grid.ClosedPrintWords

/-! Mark one work cell per bit of a short word, then count the marks
into a full register. The short word may have a different capacity. -/
namespace Grid.Closed
open Code Register CircuitTape
namespace Macro

private def markOne (i j : Fin r) : Code r :=
  put j true ≫ₛ move (.work j) .right ≫ₛ move (.work i) .right

private theorem replicate_tail {α : Type} (b : α) (n : ℕ) (xs : List α) :
    List.replicate (n+1) b ++ xs = List.replicate n b ++ b::xs := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

private theorem mark_run (s : Store r) {i j : Fin r} (hne : i ≠ j) (bs before marks : List Bool) (left : ℕ) :
    Eval (.repeatWhile (.not (.endmark (.work i))) (markOne i j))
      ((s.setHead (.work i) ⟨before,bs⟩).setHead (.work j) ⟨marks,List.replicate (bs.length+left) false⟩) []
      ((s.setHead (.work i) ⟨bs.reverse++before,[]⟩).setHead (.work j)
        ⟨List.replicate bs.length true ++ marks,List.replicate left false⟩) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  induction bs generalizing before marks with
  | nil =>
    simp only [List.length_nil,List.reverse_nil,List.nil_append,zero_add,List.replicate]
    apply Eval.stop
    simp [Test.eval,Store.get_setHead_other _ _ _ _ hn,Tape.endmark]
  | cons b t ih =>
    let u := s.setHead (.work i) ⟨before,b::t⟩
    let l := List.replicate (t.length+left) false
    have hl : List.replicate ((b::t).length+left) false = false::l := by
      rw [show (b::t).length+left = (t.length+left)+1 by simp; omega]
      rfl
    have he := put_eval (u.setHead (.work j) ⟨marks,false::l⟩) j true
    simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at he
    have hh := move_eval (u.setHead (.work j) ⟨marks,true::l⟩) (.work j) .right
    simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hh
    have hr := move_eval (u.setHead (.work j) ⟨true::marks,l⟩) (.work i) .right
    rw [Store.get_setHead_other _ _ _ _ hn] at hr
    simp only [u,Store.get_setHead,Side.move,Tape.rightStep] at hr
    rw [Store.setHead_comm _ (.work j) (.work i) _ _ hn.symm,Store.setHead_setHead] at hr
    rw [hl]
    refine Eval.again ?_ (he.seq (hh.seq hr)) ?_
    · simp [Test.eval,u,Store.get_setHead_other _ _ _ _ hn,Tape.endmark]
    · have heq : List.replicate (b::t).length true ++ marks = List.replicate t.length true ++ true::marks := by
        exact replicate_tail true t.length marks
      simpa only [heq,List.reverse_cons,List.append_assoc,List.singleton_append,l] using ih (b::before) (true::marks)

theorem ruler_eval (s : Store r) {i j : Fin r} (hne : i ≠ j) (bs dest : List Bool) (hlen : bs.length ≤ dest.length) :
    Eval (ruler i j) ((s.setHead (.work i) (.start bs)).setHead (.work j) (.start dest)) []
      ((s.setHead (.work i) (.start bs)).setHead (.work j)
        (.start (List.replicate bs.length true ++ List.replicate (dest.length-bs.length) false))) := by
  have hn : (Head.work i : Head r) ≠ .work j := fun e => hne (Head.work.inj e)
  let left := dest.length-bs.length
  have hL : bs.length+left = dest.length := by dsimp [left]; omega
  have ha := erase_eval (s.setHead (.work i) (.start bs)) j dest
  have hb := mark_run s hne bs [] [] left
  simp only [hL,List.append_nil] at hb
  let t := (s.setHead (.work i) ⟨bs.reverse,[]⟩).setHead (.work j)
    ⟨List.replicate bs.length true,List.replicate left false⟩
  have hc := rewind_eval t (.work i)
  simp only [t,Store.get_setHead_other _ _ _ _ hn,Store.get_setHead,Tape.bits,List.reverse_reverse,List.append_nil] at hc
  rw [Store.setHead_comm _ (.work j) (.work i) _ _ hn.symm,Store.setHead_setHead] at hc
  have hd := rewind_eval ((s.setHead (.work i) (.start bs)).setHead (.work j)
    ⟨List.replicate bs.length true,List.replicate left false⟩) (.work j)
  simp only [Store.get_setHead,Tape.bits,List.reverse_replicate,Store.setHead_setHead] at hd
  exact ha.seq (hb.seq (hc.seq hd))

private theorem bump_uses (i j : Fin r) (h : i ≠ j) : (bumpFixed j).uses i = false := by
  simp [bumpFixed,carry,rewind,put,move,Code.uses,Atom.uses,Test.uses,Head.uses,h]

private theorem count_marks (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {i j : Fin r} (hne : i ≠ j) (before tail : List Bool) (n : ℕ) (ht : tail.headD false = false)
    (hf : v j+n < 2^w) :
    Eval (.repeatWhile (.bit (.work i)) (bumpFixed j ≫ₛ move (.work i) .right))
      ((bank input w v).replace i ⟨before,List.replicate n true ++ tail⟩) []
      ((bank input w (Function.update v j (v j+n))).replace i ⟨List.replicate n true ++ before,tail⟩) := by
  induction n generalizing v before with
  | zero =>
    simpa [Function.update_eq_self,List.replicate,List.nil_append] using
      (Eval.stop (s := (bank input w v).replace i ⟨before,tail⟩)
        (b := .bit (.work i)) (p := bumpFixed j ≫ₛ move (.work i) .right)
        (by simpa [Test.eval,Head.get,Tape.bit] using ht))
  | succ n ih =>
    let u := Function.update v j (v j+1)
    have hF : v j+1 < 2^w := by omega
    have hu := updates_fit hv j _ hF
    have ha := Code.Eval.keep (inc_changes input w v hv j hF) i
      ⟨before,List.replicate (n+1) true ++ tail⟩ (bump_uses i j hne)
    have hb := move_eval ((bank input w u).replace i ⟨before,List.replicate (n+1) true ++ tail⟩) (.work i) .right
    have hc : u j+n < 2^w := by simp [u]; omega
    have hd := ih u hu (true::before) hc
    have hComp : Function.update u j (u j+n) = Function.update v j (v j+(n+1)) := by
      simp [u,Function.update_idem,Nat.add_right_comm,Nat.add_assoc]
    have hRep : List.replicate (n+1) true ++ before = List.replicate n true ++ true::before := by
      exact replicate_tail true n before
    rw [hComp,← hRep] at hd
    have moveBit : Eval (move (.work i) .right)
        ((bank input w u).replace i ⟨before,List.replicate (n+1) true ++ tail⟩) []
        ((bank input w u).replace i ⟨true::before,List.replicate n true ++ tail⟩) := by
      have q : (Head.work i).get ((bank input w u).replace i ⟨before,List.replicate (n+1) true ++ tail⟩) =
          ⟨before,List.replicate (n+1) true ++ tail⟩ := Store.work_replace ..
      rw [q] at hb
      simpa only [Side.move,List.replicate,List.cons_append,Tape.rightStep,Store.setHead,
        Store.replace,Function.update_idem] using hb
    refine Eval.again ?_ (ha.seq moveBit) hd
    simp [Test.eval,Head.get,Tape.bit,List.replicate]

theorem countRuler_eval (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {i j : Fin r} (hne : i ≠ j) (n : ℕ) (hN : n < 2^w) (tail : List Bool)
    (ht : tail.headD false = false) :
    Eval (countRuler i j)
      ((bank input w v).replace i (.start (List.replicate n true ++ tail))) []
      ((bank input w (Function.update v j n)).replace i (.start (List.replicate n true ++ tail))) := by
  let u := Function.update v j 0
  let t := List.replicate n true ++ tail
  have hu := updates_fit hv j 0 (Nat.two_pow_pos w)
  have he : (erase j).uses i = false := by
    simp [erase,rewind,move,put,Code.uses,Test.uses,Head.uses,Atom.uses,hne]
  have ha := Code.Eval.keep (erase_changes input w v j) i (.start t) he
  have hb := count_marks input w u hu hne [] tail n ht (by simpa [u] using hN)
  simp [u,Function.update_idem] at hb
  have hc := rewind_eval ((bank input w (Function.update v j n)).replace i
    ⟨List.replicate n true,tail⟩) (.work i)
  have q : (Head.work i).get ((bank input w (Function.update v j n)).replace i
      ⟨List.replicate n true,tail⟩) = ⟨List.replicate n true,tail⟩ := Store.work_replace ..
  rw [q] at hc
  simp only [Tape.bits,List.reverse_replicate,Store.setHead,Store.replace,Function.update_idem] at hc
  exact ha.seq (hb.seq hc)

end Macro
end Grid.Closed
