import Grid.ClosedMacros
import Grid.CircuitRunInput

/-! A binary counter grown one cell at a time by ripple carry. The
bootstrap scan starts with empty work tapes and never receives a length. -/
namespace Grid.Closed
open Code CircuitRun CircuitTape

namespace Macro

def carry (i : Fin r) : Code r :=
  .repeatWhile (.bit (.work i)) (put i false ≫ₛ move (.work i) .right)

def carryStop (i : Fin r) : Code r :=
  .branch (.endmark (.work i)) (extend i ≫ₛ put i true) (put i true)

def bump (i : Fin r) : Code r := carry i ≫ₛ carryStop i ≫ₛ rewind (.work i)

def carryTape (a : List Bool) : List Bool → Tape
  | [] => ⟨a,[]⟩
  | false::t => ⟨a,false::t⟩
  | true::t => carryTape (false::a) t

theorem carry_eval (s : Store r) (i : Fin r) (a b : List Bool) :
    Eval (carry i) (s.setHead (.work i) ⟨a,b⟩) [] (s.setHead (.work i) (carryTape a b)) := by
  induction b generalizing a with
  | nil => exact .stop (by simp [Test.eval,Head.get,Store.setHead,Tape.bit])
  | cons x t ih =>
    cases x
    · exact .stop (by simp [Test.eval,Head.get,Store.setHead,Tape.bit])
    · have h₁ := put_eval (s.setHead (.work i) ⟨a,true::t⟩) i false
      change Eval (put i false) _ _ ((s.setHead (.work i) ⟨a,true::t⟩).setHead (.work i)
        (((s.setHead (.work i) ⟨a,true::t⟩).work i).put false)) at h₁
      simp only [Store.setHead,Store.work_replace,Tape.put] at h₁
      have h₁' : Eval (put i false) (s.setHead (.work i) ⟨a,true::t⟩) []
          (s.setHead (.work i) ⟨a,false::t⟩) := by
        simpa [Store.setHead,Store.replace,Function.update_idem] using h₁
      have h₂ := move_eval (s.setHead (.work i) ⟨a,false::t⟩) (.work i) .right
      simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at h₂
      exact .again (by simp [Test.eval,Head.get,Store.setHead,Tape.bit]) (h₁'.seq h₂) (ih (false::a))

def carryFinished (t : Tape) : Tape :=
  match t.right with
  | [] => ⟨t.left,[true]⟩
  | _::q => ⟨t.left,true::q⟩

theorem carryStop_eval (s : Store r) (i : Fin r) (a b : List Bool) :
    Eval (carryStop i) (s.setHead (.work i) ⟨a,b⟩) []
      (s.setHead (.work i) (carryFinished ⟨a,b⟩)) := by
  cases b with
  | nil =>
    apply Eval.yes (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark])
    have he := extend_eval (s.setHead (.work i) ⟨a,[]⟩) i
    have hp := put_eval (s.setHead (.work i) ⟨a,[false]⟩) i true
    simp only [Store.work_setHead_work,Tape.extend,Store.setHead_setHead] at he
    simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
    exact he.seq hp
  | cons u b =>
    apply Eval.no (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark])
    have hp := put_eval (s.setHead (.work i) ⟨a,u::b⟩) i true
    simpa only [carryFinished,Store.work_setHead_work,Tape.put,Store.setHead_setHead]
      using hp

theorem carryFinished_bits (a b : List Bool) :
    (carryFinished (carryTape a b)).bits = a.reverse ++ increment b := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih =>
    cases x
    · rfl
    · change (carryFinished (carryTape (false::a) b)).bits = _
      rw [ih]
      simp [increment,List.reverse_cons,List.append_assoc]

theorem bump_eval (s : Store r) (i : Fin r) (l : List Bool) :
    Eval (bump i) (s.setHead (.work i) (Tape.start l)) []
      (s.setHead (.work i) (Tape.start (increment l))) := by
  have ha := carry_eval s i [] l
  cases ht : carryTape [] l with
  | mk a b =>
    rw [ht] at ha
    have hb := carryStop_eval s i a b
    have hc := rewind_eval (s.setHead (.work i) (carryFinished ⟨a,b⟩)) (.work i)
    simp only [Store.get_setHead,Store.setHead_setHead] at hc
    have hd := carryFinished_bits [] l
    rw [ht,List.reverse_nil,List.nil_append] at hd
    exact ha.seq (hb.seq (hd ▸ hc))

def scanLength (i : Fin r) : Code r :=
  .repeatWhile (.not (.endmark .input)) (bump i ≫ₛ move .input .right)

theorem scanLength_eval (s : Store r) (i : Fin r) (a b seen : List Bool) :
    Eval (scanLength i) ((s.setHead .input ⟨a,b⟩).setHead (.work i) (Tape.start seen)) []
      ((s.setHead .input ⟨b.reverse++a,[]⟩).setHead (.work i) (Tape.start (countInput b seen))) := by
  induction b generalizing a seen with
  | nil =>
    apply Eval.stop
    have h := Store.get_setHead_other (s.setHead .input ⟨a,[]⟩) (.work i) .input (Tape.start seen) (by intro h; cases h)
    simp only [Store.get_setHead] at h
    simp [Test.eval,h,Tape.endmark]
  | cons x b ih =>
    have ha := bump_eval (s.setHead .input ⟨a,x::b⟩) i seen
    have hb := move_eval ((s.setHead .input ⟨a,x::b⟩).setHead (.work i) (Tape.start (increment seen))) .input .right
    rw [Store.get_setHead_other _ _ _ _ (by intro h; cases h),Store.get_setHead,Side.move,Tape.rightStep] at hb
    rw [Store.setHead_comm _ (.work i) .input _ _ (by intro h; cases h),Store.setHead_setHead] at hb
    unfold scanLength
    apply Eval.again (x := []) (y := []) _ (ha.seq hb)
    · simpa only [scanLength,List.reverse_cons,List.append_assoc,List.singleton_append,countInput] using ih (x::a) (increment seen)
    · simp [Test.eval,Store.get_setHead_other _ _ _ _ (show (Head.input : Head r) ≠ .work i from by intro h; cases h),Tape.endmark]

def lengthPlusTwo (i : Fin r) : Code r := bump i ≫ₛ bump i ≫ₛ scanLength i ≫ₛ rewind .input

theorem lengthPlusTwo_eval (i : Fin r) (bits : List Bool) :
    Eval (lengthPlusTwo i) (Store.start r bits) []
      ((Store.start r bits).setHead (.work i) (Tape.start (countInput bits [false,true]))) := by
  let s := Store.start r bits
  have hi : s.setHead (.work i) (Tape.start []) = s := by
    change s.setHead (.work i) ((Head.work i).get s) = s
    exact Store.setHead_self ..
  have hs : s.setHead .input (Tape.start bits) = s := by
    change s.setHead .input ((Head.input : Head r).get s) = s
    exact Store.setHead_self ..
  have h₁ := bump_eval s i []
  have h₂ := bump_eval s i [true]
  have h₃ := scanLength_eval s i [] bits [false,true]
  have h₄ := rewind_eval ((s.setHead .input ⟨bits.reverse,[]⟩).setHead (.work i)
    (Tape.start (countInput bits [false,true]))) .input
  rw [Store.get_setHead_other _ _ _ _ (by intro h; cases h),Store.get_setHead] at h₄
  rw [Store.setHead_comm _ (.work i) .input _ _ (by intro h; cases h),Store.setHead_setHead] at h₄
  simp only [Tape.bits,List.reverse_reverse,List.append_nil,hs] at h₄
  rw [hi] at h₁
  change Eval (scanLength i) ((s.setHead .input (Tape.start bits)).setHead (.work i) (Tape.start [false,true])) []
    ((s.setHead .input ⟨bits.reverse++[],[]⟩).setHead (.work i) (Tape.start (countInput bits [false,true]))) at h₃
  rw [hs,List.append_nil] at h₃
  exact h₁.seq (h₂.seq (h₃.seq h₄))

end Macro
end Grid.Closed
