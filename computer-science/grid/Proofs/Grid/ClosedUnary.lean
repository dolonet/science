import Grid.ClosedSpace

/-! A destructive unary sender. Its only counter is a binary tape word.
Each iteration finds its lowest one, clears it and sets all lower bits.
All loops use marker and cell tests. -/
namespace Grid.Closed
open Code CircuitTape
namespace Macro

def seekOne (i : Fin r) : Code r :=
  .repeatWhile (.and (.not (.endmark (.work i))) (.not (.bit (.work i))))
    (move (.work i) .right)

def fillLeft (i : Fin r) : Code r :=
  .repeatWhile (.not (.first (.work i))) (move (.work i) .left ≫ₛ put i true)

def sendOnes (i : Fin r) : Code r :=
  .repeatWhile (.not (.endmark (.work i)))
    (put i false ≫ₛ fillLeft i ≫ₛ emit true ≫ₛ seekOne i)

def unary (i : Fin r) : Code r := seekOne i ≫ₛ sendOnes i ≫ₛ emit false ≫ₛ rewind (.work i)

def seekTape (a : List Bool) : List Bool → Tape
  | [] => ⟨a,[]⟩
  | true::t => ⟨a,true::t⟩
  | false::t => seekTape (false::a) t

theorem seekOne_eval (s : Store r) (i : Fin r) (a b : List Bool) :
    Eval (seekOne i) (s.setHead (.work i) ⟨a,b⟩) [] (s.setHead (.work i) (seekTape a b)) := by
  induction b generalizing a with
  | nil => exact .stop (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark])
  | cons x t ih =>
    cases x
    · have h := move_eval (s.setHead (.work i) ⟨a,false::t⟩) (.work i) .right
      simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at h
      exact .again (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark,Tape.bit]) h (ih (false::a))
    · exact .stop (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark,Tape.bit])

theorem replicate_snoc (k : ℕ) (b : Bool) :
    List.replicate (k+1) b = List.replicate k b ++ [b] := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons b) ih

theorem fillLeft_eval (s : Store r) (i : Fin r) (a b : List Bool) :
    Eval (fillLeft i) (s.setHead (.work i) ⟨a,b⟩) []
      (s.setHead (.work i) (Tape.start (List.replicate a.length true ++ b))) := by
  induction a generalizing b with
  | nil => exact .stop (by simp [Test.eval,Head.get,Store.setHead,Tape.first])
  | cons x t ih =>
    have h₁ := move_eval (s.setHead (.work i) ⟨x::t,b⟩) (.work i) .left
    simp only [Store.get_setHead,Side.move,Tape.leftStep,Store.setHead_setHead] at h₁
    have h₂ := put_eval (s.setHead (.work i) ⟨t,x::b⟩) i true
    simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at h₂
    simpa only [fillLeft,List.length_cons,replicate_snoc,List.append_assoc,List.singleton_append]
      using Eval.again (b := .not (.first (.work i)))
        (by simp [Test.eval,Head.get,Store.setHead,Tape.first]) (h₁.seq h₂) (ih (true::b))

theorem seekTape_cases (a b : List Bool) :
    (∃ k, seekTape a b = ⟨List.replicate k false ++ a,[]⟩ ∧ b = List.replicate k false) ∨
    ∃ k t, seekTape a b = ⟨List.replicate k false ++ a,true::t⟩ ∧ b = List.replicate k false ++ true::t := by
  induction b generalizing a with
  | nil => exact .inl ⟨0,rfl,rfl⟩
  | cons x b ih =>
    cases x
    · rcases ih (false::a) with ⟨k,h₁,h₂⟩ | ⟨k,t,h₁,h₂⟩
      · refine .inl ⟨k+1,?_,by rw [h₂,List.replicate_succ]⟩
        simpa only [seekTape,replicate_snoc,List.append_assoc,List.singleton_append] using h₁
      · refine .inr ⟨k+1,t,?_,by rw [h₂,List.replicate_succ]; rfl⟩
        simpa only [seekTape,replicate_snoc,List.append_assoc,List.singleton_append] using h₁
    · exact .inr ⟨0,b,rfl,rfl⟩

theorem little_zeros (k : ℕ) : littleValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,littleValue,ih]

theorem little_decrement (k : ℕ) (t : List Bool) :
    littleValue (List.replicate k true ++ false::t) + 1 =
      littleValue (List.replicate k false ++ true::t) := by
  induction k with
  | zero => simp [littleValue,Nat.add_comm]
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    change 1 + 2 * littleValue (List.replicate k true ++ false::t) + 1 =
      0 + 2 * littleValue (List.replicate k false ++ true::t)
    omega

theorem sendOnes_eval (s : Store r) (i : Fin r) (l : List Bool) :
    Eval (sendOnes i) (s.setHead (.work i) (seekTape [] l))
      (List.replicate (littleValue l) true)
      (s.setHead (.work i) ⟨List.replicate l.length false,[]⟩) := by
  generalize h : littleValue l = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    rcases seekTape_cases [] l with ⟨k,ht,hl⟩ | ⟨k,t,ht,hl⟩
    · rw [hl,little_zeros] at h
      subst n
      rw [ht,hl,List.length_replicate,List.append_nil]
      exact .stop (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark])
    · let d := List.replicate k true ++ false::t
      have hd : littleValue d+1 = littleValue l := by rw [hl]; exact little_decrement k t
      have hh : littleValue d < n := by omega
      have hdlen : d.length = l.length := by rw [hl]; simp [d]
      have hp := put_eval (s.setHead (.work i) ⟨List.replicate k false,true::t⟩) i false
      simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
      have hf := fillLeft_eval s i (List.replicate k false) (false::t)
      simp only [List.length_replicate] at hf
      have he := (Eval.atom (.emit true) (s.setHead (.work i) (Tape.start d)))
      have hs := seekOne_eval s i [] d
      have hnext := ih (littleValue d) hh d rfl
      rw [hdlen] at hnext
      rw [ht,List.append_nil,← h,← hd,List.replicate_succ]
      exact .again (by simp [Test.eval,Head.get,Store.setHead,Tape.endmark])
        (hp.seq (hf.seq (he.seq hs))) hnext

theorem unary_eval (s : Store r) (i : Fin r) (l : List Bool) :
    Eval (unary i) (s.setHead (.work i) (Tape.start l))
      (List.replicate (littleValue l) true ++ [false])
      (s.setHead (.work i) (Tape.start (List.replicate l.length false))) := by
  have hw := seekOne_eval s i [] l
  have hc := sendOnes_eval s i l
  have he := Eval.atom (.emit false) (s.setHead (.work i) ⟨List.replicate l.length false,[]⟩)
  have hr := rewind_eval (s.setHead (.work i) ⟨List.replicate l.length false,[]⟩) (.work i)
  simp only [Store.get_setHead,Tape.bits,List.reverse_replicate,List.append_nil,Store.setHead_setHead] at hr
  exact hw.seq (hc.seq (he.seq hr))

@[simp] theorem unary_noExtend (i : Fin r) : (unary i).noExtend = true := rfl

end Macro
end Grid.Closed
