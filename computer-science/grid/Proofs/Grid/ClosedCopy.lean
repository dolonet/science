import Grid.ClosedAllocate

/-! Simultaneous tape scans for copying a word or sending a prefix.
A separate tape supplies the prefix width through its end marker. -/
namespace Grid.Closed
open Code
namespace Macro

def copyBit (h : Head r) (dest : Fin r) : Code r := .branch (.bit h) (put dest true) (put dest false)

def copyTail (h : Head r) (dest : Fin r) : Code r :=
  .repeatWhile (.not (.endmark h)) (copyBit h dest ≫ₛ move h .right ≫ₛ move (.work dest) .right)

def copy (h : Head r) (dest : Fin r) : Code r := copyTail h dest ≫ₛ rewind h ≫ₛ rewind (.work dest)

def prefixTail (h k : Head r) : Code r :=
  .repeatWhile (.not (.endmark k)) (emitBit h ≫ₛ move h .right ≫ₛ move k .right)

def emitPrefix (h k : Head r) : Code r := prefixTail h k ≫ₛ rewind h ≫ₛ rewind k

theorem copyBit_eval (s : Store r) (h : Head r) (dest : Fin r) :
    Eval (copyBit h dest) s [] (s.setHead (.work dest) ((s.work dest).put (h.get s).bit)) := by
  cases he : (h.get s).bit
  · exact .no he (put_eval _ _ _)
  · exact .yes he (put_eval _ _ _)

theorem copyTail_eval (s : Store r) (h : Head r) (j : Fin r) (hd : h ≠ .work j)
    (a b c d : List Bool) (hc : b.length = d.length) :
    Eval (copyTail h j) ((s.setHead h ⟨a,b⟩).setHead (.work j) ⟨c,d⟩) []
      ((s.setHead h ⟨b.reverse++a,[]⟩).setHead (.work j) ⟨b.reverse++c,[]⟩) := by
  induction b generalizing a c d with
  | nil =>
    have he : d = [] := by simpa using hc.symm
    subst d
    exact .stop (by simp [Test.eval,Store.get_setHead_other _ _ _ _ hd,Tape.endmark])
  | cons x b ih =>
    cases d with
    | nil => simp at hc
    | cons y d =>
      let u := s.setHead h ⟨a,x::b⟩
      have ht : h.get (u.setHead (.work j) ⟨c,y::d⟩) = ⟨a,x::b⟩ := by
        simp [Store.get_setHead_other _ _ _ _ hd,u]
      have hp := copyBit_eval (u.setHead (.work j) ⟨c,y::d⟩) h j
      simp only [ht,Tape.bit,List.headD_cons,Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
      have hm := move_eval (u.setHead (.work j) ⟨c,x::d⟩) h .right
      rw [Store.get_setHead_other _ _ _ _ hd] at hm
      simp only [u,Store.get_setHead,Side.move,Tape.rightStep] at hm
      rw [Store.setHead_comm _ (.work j) h _ _ hd.symm,Store.setHead_setHead] at hm
      have hn := move_eval ((s.setHead h ⟨x::a,b⟩).setHead (.work j) ⟨c,x::d⟩) (.work j) .right
      simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hn
      have hh := ih (x::a) (x::c) d (by simpa using hc)
      have hb : (.not (.endmark h) : Test r).eval (u.setHead (.work j) ⟨c,y::d⟩) = true := by
        simp [Test.eval,ht,Tape.endmark]
      simpa only [copyTail,u,List.reverse_cons,List.append_assoc,List.singleton_append] using
        Eval.again hb (hp.seq (hm.seq hn)) hh

theorem copy_eval (s : Store r) (h : Head r) (j : Fin r) (hd : h ≠ .work j)
    (b d : List Bool) (hc : b.length = d.length) :
    Eval (copy h j) ((s.setHead h (Tape.start b)).setHead (.work j) (Tape.start d)) []
      ((s.setHead h (Tape.start b)).setHead (.work j) (Tape.start b)) := by
  have hc' := copyTail_eval s h j hd [] b [] d hc
  simp only [List.append_nil] at hc'
  have hr := rewind_eval ((s.setHead h ⟨b.reverse,[]⟩).setHead (.work j) ⟨b.reverse,[]⟩) h
  simp only [Store.get_setHead_other _ _ _ _ hd,Store.get_setHead,Tape.bits,List.reverse_reverse,List.append_nil] at hr
  rw [Store.setHead_comm _ (.work j) h _ _ hd.symm,Store.setHead_setHead] at hr
  have hj := rewind_eval ((s.setHead h (Tape.start b)).setHead (.work j) ⟨b.reverse,[]⟩) (.work j)
  simp only [Store.get_setHead,Tape.bits,List.reverse_reverse,List.append_nil,Store.setHead_setHead] at hj
  exact hc'.seq (hr.seq hj)

theorem prefixTail_eval (s : Store r) (h k : Head r) (hd : h ≠ k)
    (a b c d : List Bool) (hc : d.length ≤ b.length) :
    Eval (prefixTail h k) ((s.setHead h ⟨a,b⟩).setHead k ⟨c,d⟩) (b.take d.length)
      ((s.setHead h ⟨(b.take d.length).reverse++a,b.drop d.length⟩).setHead k ⟨d.reverse++c,[]⟩) := by
  induction d generalizing a b c with
  | nil => exact .stop (by simp [Test.eval,Tape.endmark])
  | cons y d ih =>
    cases b with
    | nil => simp at hc
    | cons x b =>
      let u := s.setHead h ⟨a,x::b⟩
      have ht : h.get (u.setHead k ⟨c,y::d⟩) = ⟨a,x::b⟩ := by simp [Store.get_setHead_other _ _ _ _ hd,u]
      have he := emitBit_eval (u.setHead k ⟨c,y::d⟩) h
      simp only [ht,Tape.bit,List.headD_cons] at he
      have hm := move_eval (u.setHead k ⟨c,y::d⟩) h .right
      simp only [ht,Side.move,Tape.rightStep] at hm
      rw [Store.setHead_comm _ k h _ _ hd.symm,Store.setHead_setHead] at hm
      have hn := move_eval ((s.setHead h ⟨x::a,b⟩).setHead k ⟨c,y::d⟩) k .right
      simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hn
      have hh := ih (x::a) b (y::c) (by simpa using hc)
      have hb : (.not (.endmark k) : Test r).eval (u.setHead k ⟨c,y::d⟩) = true := by simp [Test.eval,Tape.endmark]
      simpa only [prefixTail,u,List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.append_nil] using Eval.again hb (he.seq (hm.seq hn)) hh

theorem emitPrefix_eval (s : Store r) (h k : Head r) (hd : h ≠ k)
    (b d : List Bool) (hc : d.length ≤ b.length) :
    Eval (emitPrefix h k) ((s.setHead h (Tape.start b)).setHead k (Tape.start d))
      (b.take d.length) ((s.setHead h (Tape.start b)).setHead k (Tape.start d)) := by
  have hp := prefixTail_eval s h k hd [] b [] d hc
  simp only [List.append_nil] at hp
  have hr := rewind_eval ((s.setHead h ⟨(b.take d.length).reverse,b.drop d.length⟩).setHead k ⟨d.reverse,[]⟩) h
  simp only [Store.get_setHead_other _ _ _ _ hd,Store.get_setHead,Tape.bits,List.reverse_reverse,List.take_append_drop] at hr
  rw [Store.setHead_comm _ k h _ _ hd.symm,Store.setHead_setHead] at hr
  have hk := rewind_eval ((s.setHead h (Tape.start b)).setHead k ⟨d.reverse,[]⟩) k
  simp only [Store.get_setHead,Tape.bits,List.reverse_reverse,List.append_nil,Store.setHead_setHead] at hk
  simpa only [List.append_nil] using hp.seq (hr.seq hk)

end Macro
end Grid.Closed
