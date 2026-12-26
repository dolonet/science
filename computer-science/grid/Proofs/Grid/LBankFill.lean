import Grid.LBankBasic
import Grid.ClosedCapacity

/-! Give the bootstrap tape the same width as all the other registers
after its initial value has been saved. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def clearCell (j : Fin r) : Code r :=
  extend j ≫ₛ put j false ≫ₛ move (.work j) .right

def fill (i j : Fin r) : Code r :=
  .repeatWhile (.not (.endmark (.work i))) (clearCell j ≫ₛ move (.work i) .right)

def align (i j : Fin r) : Code r :=
  fill i j ≫ₛ rewind (.work i) ≫ₛ rewind (.work j)

theorem clearCell_eval (s : Store r) (j : Fin r) (l t : List Bool) :
    Eval (clearCell j) (s.setHead (.work j) ⟨l,t⟩) []
      (s.setHead (.work j) ⟨false::l,t.tail⟩) := by
  have he := extend_eval (s.setHead (.work j) ⟨l,t⟩) j
  simp only [Store.work_setHead_work,Store.setHead_setHead] at he
  have hp := put_eval (s.setHead (.work j) (Tape.extend ⟨l,t⟩)) j false
  simp only [Store.work_setHead_work,Store.setHead_setHead] at hp
  have hm := move_eval (s.setHead (.work j) ((Tape.extend ⟨l,t⟩).put false)) (.work j) .right
  simp only [Store.get_setHead,Store.setHead_setHead] at hm
  have H := he.seq (hp.seq hm)
  cases t <;> exact H

theorem fill_eval (s : Store r) {i j : Fin r} (hij : i ≠ j) (a b l t : List Bool)
    (ht : t.length ≤ b.length) :
    Eval (fill i j) ((s.setHead (.work i) ⟨a,b⟩).setHead (.work j) ⟨l,t⟩) []
      ((s.setHead (.work i) ⟨b.reverse++a,[]⟩).setHead (.work j)
        ⟨List.replicate b.length false ++ l,[]⟩) := by
  have h' : (Head.work i : Head r) ≠ .work j := fun e => hij (Head.work.inj e)
  induction b generalizing a l t with
  | nil =>
    have : t = [] := by simpa using ht
    subst t
    simp only [fill,List.reverse_nil,List.nil_append,List.length_nil,List.replicate_zero]
    exact .stop (by simp [Test.eval,Store.get_setHead_other _ _ _ _ h',Tape.endmark])
  | cons x b ih =>
    have hg := clearCell_eval (s.setHead (.work i) ⟨a,x::b⟩) j l t
    have hm := move_eval ((s.setHead (.work i) ⟨a,x::b⟩).setHead (.work j)
      ⟨false::l,t.tail⟩) (.work i) .right
    rw [Store.get_setHead_other _ _ _ _ h',Store.get_setHead,Side.move,Tape.rightStep] at hm
    rw [Store.setHead_comm _ (.work j) (.work i) _ _ (Ne.symm h'),Store.setHead_setHead] at hm
    have hn := ih (x::a) (false::l) t.tail (by simp at ht ⊢; omega)
    have hb : (.not (.endmark (.work i)) : Test r).eval ((s.setHead (.work i) ⟨a,x::b⟩).setHead (.work j) ⟨l,t⟩) = true := by
      simp [Test.eval,Store.get_setHead_other _ _ _ _ h',Tape.endmark]
    simpa only [fill,List.length_cons,replicate_snoc,List.reverse_cons,List.append_assoc,List.singleton_append]
      using Eval.again hb (hg.seq hm) hn

theorem align_eval (s : Store r) {i j : Fin r} (hij : i ≠ j) (bits t : List Bool) (ht : t.length ≤ bits.length) :
    Eval (align i j) ((s.setHead (.work i) (Tape.start bits)).setHead (.work j) (Tape.start t)) []
      ((s.setHead (.work i) (Tape.start bits)).setHead (.work j)
        (Tape.start (List.replicate bits.length false))) := by
  have h' : (Head.work i : Head r) ≠ .work j := fun e => hij (Head.work.inj e)
  let u := s.setHead (.work i) ⟨bits.reverse,[]⟩
  let v : Tape := ⟨List.replicate bits.length false,[]⟩
  have ha := fill_eval s hij [] bits [] t ht
  simp only [List.append_nil] at ha
  have hi := rewind_eval (u.setHead (.work j) v) (.work i)
  rw [Store.get_setHead_other _ _ _ _ h'] at hi
  have he : (Head.work i).get u = ⟨bits.reverse,[]⟩ := Store.get_setHead ..
  rw [he,Tape.bits,List.reverse_reverse,List.append_nil] at hi
  rw [Store.setHead_comm _ (.work j) (.work i) _ _ (Ne.symm h')] at hi
  simp only [u,Store.setHead_setHead] at hi
  have hj := rewind_eval ((s.setHead (.work i) (Tape.start bits)).setHead (.work j) v) (.work j)
  simp only [Store.get_setHead,Store.setHead_setHead] at hj
  simp only [v,Tape.bits,List.reverse_replicate,List.append_nil] at hj
  exact ha.seq (hi.seq hj)

end Grid.LBank
