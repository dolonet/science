import Grid.ClosedCompile

/-! Basic closed subprograms. A traversal uses tape markers as tests
and has no numerical cursor or hidden list-valued register. -/
namespace Grid.Closed
open Code

namespace Store

def setHead (s : Store r) (h : Head r) (v : Tape) : Store r :=
  match h with
  | .input => {s with source := v}
  | .work i => s.replace i v

@[simp] theorem get_setHead (s : Store r) (h : Head r) (t : Tape) : h.get (s.setHead h t) = t := by
  cases h <;> simp [Head.get,setHead]

@[simp] theorem work_setHead_work (s : Store r) (i : Fin r) (t : Tape) :
    (s.setHead (.work i) t).work i = t := s.work_replace i t

@[simp] theorem setHead_self (s : Store r) (h : Head r) : s.setHead h (h.get s) = s := by
  cases h with
  | input => cases s; rfl
  | work i => simp [setHead,replace,Head.get,Function.update_eq_self]

@[simp] theorem setHead_setHead (s : Store r) (h : Head r) (a b : Tape) :
    (s.setHead h a).setHead h b = s.setHead h b := by
  cases h with
  | input => rfl
  | work i => simp [setHead,replace,Function.update_idem]

@[simp] theorem get_setHead_other (s : Store r) (h k : Head r) (t : Tape) (hh : k ≠ h) :
    k.get (s.setHead h t) = k.get s := by
  cases h with
  | input => cases k <;> simp_all [Head.get,setHead]
  | work i =>
    cases k with
    | input => rfl
    | work j =>
      have hi : j ≠ i := fun e => hh (congrArg Head.work e)
      simp [Head.get,setHead,hi]

theorem setHead_comm (s : Store r) (h k : Head r) (a b : Tape) (hh : h ≠ k) :
    (s.setHead h a).setHead k b = (s.setHead k b).setHead h a := by
  cases h with
  | input => cases k <;> simp_all [setHead,replace]
  | work i =>
    cases k with
    | input => rfl
    | work j =>
      have hi : i ≠ j := fun e => hh (congrArg Head.work e)
      simp [setHead,replace,Function.update_comm hi]

end Store

namespace Macro

def move (h : Head r) (d : Side) : Code r := .atom (.move h d)
def put (i : Fin r) (v : Bool) : Code r := .atom (.put i v)
def extend (i : Fin r) : Code r := .atom (.extend i)
def emit (v : Bool) : Code r := .atom (.emit v)

def rewind (h : Head r) : Code r := .repeatWhile (.not (.first h)) (move h .left)
def advance (h : Head r) : Code r := .repeatWhile (.not (.endmark h)) (move h .right)
def emitBit (h : Head r) : Code r := .branch (.bit h) (emit true) (emit false)
def emitTail (h : Head r) : Code r := .repeatWhile (.not (.endmark h)) (emitBit h ≫ₛ move h .right)
def emitWord (h : Head r) : Code r := emitTail h ≫ₛ rewind h

theorem move_eval (s : Store r) (h : Head r) (d : Side) :
    Eval (move h d) s [] (s.setHead h (d.move (h.get s))) := by
  cases h <;> exact .atom _ _

theorem put_eval (s : Store r) (i : Fin r) (v : Bool) :
    Eval (put i v) s [] (s.setHead (.work i) ((s.work i).put v)) := .atom _ _

theorem extend_eval (s : Store r) (i : Fin r) :
    Eval (extend i) s [] (s.setHead (.work i) (s.work i).extend) := .atom _ _

theorem emitBit_eval (s : Store r) (h : Head r) : Eval (emitBit h) s [(h.get s).bit] s := by
  cases he : (h.get s).bit
  · exact .no he (.atom _ _)
  · exact .yes he (.atom _ _)

theorem rewind_eval (s : Store r) (h : Head r) :
    Eval (rewind h) s [] (s.setHead h (Tape.start (h.get s).bits)) := by
  suffices hs : ∀ a b, Eval (rewind h) (s.setHead h ⟨a,b⟩) []
      (s.setHead h (Tape.start (a.reverse++b))) by
    cases hh : h.get s with
    | mk l v =>
      have he := Store.setHead_self s h
      rw [hh] at he
      simpa [hh,he,Tape.bits] using hs l v
  intro a
  induction a with
  | nil =>
    intro b
    simpa [Tape.start] using (Eval.stop (p := move h .left)
      (s := s.setHead h ⟨[],b⟩) (b := .not (.first h)) (by simp [Test.eval,Tape.first]))
  | cons x a ih =>
    intro b
    have hm := move_eval (s.setHead h ⟨x::a,b⟩) h .left
    simp only [Store.get_setHead,Side.move,Tape.leftStep,Store.setHead_setHead] at hm
    simpa only [rewind,List.reverse_cons,List.append_assoc,List.singleton_append] using
      (Eval.again (b := .not (.first h)) (by simp [Test.eval,Tape.first]) hm (ih (x::b)))

theorem advance_eval (s : Store r) (h : Head r) :
    Eval (advance h) s [] (s.setHead h ⟨(h.get s).bits.reverse,[]⟩) := by
  suffices hs : ∀ a b, Eval (advance h) (s.setHead h ⟨a,b⟩) []
      (s.setHead h ⟨b.reverse++a,[]⟩) by
    cases hh : h.get s with
    | mk l v =>
      have he := Store.setHead_self s h
      rw [hh] at he
      simpa [hh,he,Tape.bits,List.reverse_append] using hs l v
  intro a b
  induction b generalizing a with
  | nil =>
    simpa using (Eval.stop (p := move h .right) (s := s.setHead h ⟨a,[]⟩)
      (b := .not (.endmark h)) (by simp [Test.eval,Tape.endmark]))
  | cons x b ih =>
    have hm := move_eval (s.setHead h ⟨a,x::b⟩) h .right
    simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hm
    simpa only [advance,List.reverse_cons,List.append_assoc,List.singleton_append] using
      (Eval.again (b := .not (.endmark h)) (by simp [Test.eval,Tape.endmark]) hm (ih (x::a)))

theorem emitTail_eval (s : Store r) (h : Head r) :
    Eval (emitTail h) s (h.get s).right (s.setHead h ⟨(h.get s).bits.reverse,[]⟩) := by
  suffices hs : ∀ a b, Eval (emitTail h) (s.setHead h ⟨a,b⟩) b
      (s.setHead h ⟨b.reverse++a,[]⟩) by
    cases hh : h.get s with
    | mk l v =>
      have he := Store.setHead_self s h
      rw [hh] at he
      simpa [hh,he,Tape.bits,List.reverse_append] using hs l v
  intro a b
  induction b generalizing a with
  | nil =>
    simpa using (Eval.stop (p := emitBit h ≫ₛ move h .right) (s := s.setHead h ⟨a,[]⟩)
      (b := .not (.endmark h)) (by simp [Test.eval,Tape.endmark]))
  | cons x b ih =>
    have hm := move_eval (s.setHead h ⟨a,x::b⟩) h .right
    have he := emitBit_eval (s.setHead h ⟨a,x::b⟩) h
    simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hm
    simp only [Store.get_setHead,Tape.bit,List.headD_cons] at he
    simpa only [emitTail,List.reverse_cons,List.append_assoc,List.singleton_append,List.append_nil] using
      (Eval.again (b := .not (.endmark h)) (by simp [Test.eval,Tape.endmark]) (he.seq hm) (ih (x::a)))

theorem emitWord_eval (s : Store r) (h : Head r) :
    Eval (emitWord h) s (h.get s).right (s.setHead h (Tape.start (h.get s).bits)) := by
  have hw := emitTail_eval s h
  have hr := rewind_eval (s.setHead h ⟨(h.get s).bits.reverse,[]⟩) h
  simpa [emitWord,Tape.bits] using hw.seq hr

end Macro
end Grid.Closed
