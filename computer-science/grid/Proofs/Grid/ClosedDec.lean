import Grid.ClosedCopy

/-! Decrement and zero tests reuse the same closed head movements as
the unary sender. A decrement saturates at zero. -/
namespace Grid.Closed
open Code CircuitTape CircuitRun
namespace Macro

def ifZero (i : Fin r) (yes no : Code r) : Code r :=
  seekOne i ≫ₛ .branch (.endmark (.work i)) (rewind (.work i) ≫ₛ yes) (rewind (.work i) ≫ₛ no)

def decrement (i : Fin r) : Code r := seekOne i ≫ₛ .branch (.endmark (.work i))
  (rewind (.work i)) (put i false ≫ₛ fillLeft i)

def repeatPositive (i : Fin r) (p : Code r) : Code r := seekOne i ≫ₛ
  .repeatWhile (.not (.endmark (.work i))) (rewind (.work i) ≫ₛ p ≫ₛ seekOne i) ≫ₛ rewind (.work i)

def decValue (l : List Bool) : List Bool :=
  let t := seekTape [] l
  match t.right with
  | [] => l
  | _::q => List.replicate t.left.length true ++ false::q

theorem seekTape_bits (a b : List Bool) : (seekTape a b).bits = a.reverse ++ b := by
  induction b generalizing a with
  | nil => rfl
  | cons h t ih =>
    cases h
    · simpa only [seekTape,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (false::a)
    · rfl

theorem seekOne_zero (l : List Bool) : (seekTape [] l).endmark = true ↔ littleValue l = 0 := by
  rcases seekTape_cases [] l with ⟨k,ht,hl⟩ | ⟨k,t,ht,hl⟩
  · rw [ht,hl]; simp [Tape.endmark,little_zeros]
  · have hh := little_decrement k t
    rw [ht,hl]
    simp [Tape.endmark]
    omega

theorem ifZero_eval (s : Store r) (i : Fin r) (l : List Bool) (p q : Code r) {a t}
    (h : Eval (if littleValue l = 0 then p else q) (s.setHead (.work i) (Tape.start l)) a t) :
    Eval (ifZero i p q) (s.setHead (.work i) (Tape.start l)) a t := by
  have hs := seekOne_eval s i [] l
  have hr := rewind_eval (s.setHead (.work i) (seekTape [] l)) (.work i)
  simp only [Store.get_setHead,seekTape_bits,List.reverse_nil,List.nil_append,Store.setHead_setHead] at hr
  by_cases hb : littleValue l = 0
  · rw [if_pos hb] at h
    have he := (seekOne_zero l).mpr hb
    simpa only [ifZero,List.nil_append] using
      hs.seq (Eval.yes (b := .endmark (.work i)) (q := rewind (.work i) ≫ₛ q)
        (by simpa only [Test.eval,Store.get_setHead] using he) (hr.seq h))
  · rw [if_neg hb] at h
    have he : (seekTape [] l).endmark = false := Bool.eq_false_iff.mpr (fun z => hb ((seekOne_zero l).mp z))
    simpa only [ifZero,List.nil_append] using
      hs.seq (Eval.no (b := .endmark (.work i)) (p := rewind (.work i) ≫ₛ p)
        (by simpa only [Test.eval,Store.get_setHead] using he) (hr.seq h))

theorem decrement_eval (s : Store r) (i : Fin r) (l : List Bool) :
    Eval (decrement i) (s.setHead (.work i) (Tape.start l)) [] (s.setHead (.work i) (Tape.start (decValue l))) := by
  have hs := seekOne_eval s i [] l
  rcases seekTape_cases [] l with ⟨k,ht,_⟩ | ⟨k,t,ht,_⟩
  · have hr := rewind_eval (s.setHead (.work i) (seekTape [] l)) (.work i)
    simp only [Store.get_setHead,seekTape_bits,List.reverse_nil,List.nil_append,Store.setHead_setHead] at hr
    rw [decrement,decValue,ht]
    rw [ht] at hs hr
    exact hs.seq (.yes (by simp [Test.eval,Tape.endmark]) hr)
  · rw [ht,List.append_nil] at hs
    have hp := put_eval (s.setHead (.work i) ⟨List.replicate k false,true::t⟩) i false
    simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
    have hf := fillLeft_eval s i (List.replicate k false) (false::t)
    simp only [List.length_replicate] at hf
    rw [decrement,decValue,ht,List.append_nil]
    simpa only [List.length_replicate] using hs.seq (Eval.no (b := .endmark (.work i))
      (p := rewind (.work i)) (by simp [Test.eval,Tape.endmark]) (hp.seq hf))

theorem decValue_length (l : List Bool) : (decValue l).length = l.length := by
  rcases seekTape_cases [] l with ⟨k,ht,_⟩ | ⟨k,t,ht,hl⟩
  · simp [decValue,ht]
  · unfold decValue; rw [ht,hl]; simp

theorem decValue_value (l : List Bool) : littleValue (decValue l) = littleValue l - 1 := by
  rcases seekTape_cases [] l with ⟨k,ht,hl⟩ | ⟨k,t,ht,hl⟩
  · unfold decValue; rw [ht,hl]; simp [little_zeros]
  · have hh := little_decrement k t
    have hl' : littleValue l = littleValue (List.replicate k false ++ true::t) := congrArg littleValue hl
    simp only [decValue,ht,List.append_nil,List.length_replicate]
    omega

def bumpFixed (i : Fin r) : Code r := carry i ≫ₛ put i true ≫ₛ rewind (.work i)

theorem carry_full (a l : List Bool) : (carryTape a l).endmark = true → l = List.replicate l.length true := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    cases x
    · simp [carryTape,Tape.endmark]
    · intro h
      rw [List.length_cons,List.replicate_succ,← ih (false::a) h]

theorem all_true_value (k : ℕ) : littleValue (List.replicate k true) + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Nat.pow_succ]
    change 1 + 2 * littleValue (List.replicate k true) + 1 = 2^k*2
    omega

theorem bumpFixed_eval (s : Store r) (i : Fin r) (l : List Bool) (h : littleValue l+1 < 2^l.length) :
    Eval (bumpFixed i) (s.setHead (.work i) (Tape.start l)) [] (s.setHead (.work i) (Tape.start (increment l))) := by
  have hs := carry_eval s i [] l
  have hv := carryFinished_bits [] l
  cases ht : carryTape [] l with
  | mk a b =>
    rw [ht] at hs hv
    cases b with
    | nil =>
      have he := carry_full [] l (by rw [ht]; rfl)
      rw [he,all_true_value,List.length_replicate] at h
      exact (Nat.lt_irrefl _ h).elim
    | cons x b =>
      have hp := put_eval (s.setHead (.work i) ⟨a,x::b⟩) i true
      simp only [Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
      have hr := rewind_eval (s.setHead (.work i) ⟨a,true::b⟩) (.work i)
      simp only [Store.get_setHead,Store.setHead_setHead] at hr
      change (⟨a,true::b⟩ : Tape).bits = increment l at hv
      rw [hv] at hr
      exact hs.seq (hp.seq hr)

@[simp] theorem decrement_noExtend (i : Fin r) : (decrement i).noExtend = true := rfl
@[simp] theorem bumpFixed_noExtend (i : Fin r) : (bumpFixed i).noExtend = true := rfl

end Macro
end Grid.Closed
