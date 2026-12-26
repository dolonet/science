import Grid.ClosedUnary

/-! Capacity is built by sweeping the bootstrap counter. For each of
its digits the same fixed number of cells is reserved on one work tape. -/
namespace Grid.Closed
open Code
namespace Macro

def grows (i : Fin r) : ℕ → Code r
  | 0 => .skip
  | k+1 => extend i ≫ₛ move (.work i) .right ≫ₛ grows i k

def allot (measure dest : Fin r) (scale : ℕ) : Code r :=
  .repeatWhile (.not (.endmark (.work measure))) (grows dest scale ≫ₛ move (.work measure) .right)

def allocate (measure dest : Fin r) (scale : ℕ) : Code r :=
  allot measure dest scale ≫ₛ rewind (.work measure) ≫ₛ rewind (.work dest)

theorem grows_eval (s : Store r) (i : Fin r) (k : ℕ) (l : List Bool) :
    Eval (grows i k) (s.setHead (.work i) ⟨l,[]⟩) []
      (s.setHead (.work i) ⟨List.replicate k false ++ l,[]⟩) := by
  induction k generalizing l with
  | zero => exact .skip _
  | succ k ih =>
    have he := extend_eval (s.setHead (.work i) ⟨l,[]⟩) i
    simp only [Store.work_setHead_work,Tape.extend,Store.setHead_setHead] at he
    have hm := move_eval (s.setHead (.work i) ⟨l,[false]⟩) (.work i) .right
    simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hm
    simpa only [grows,replicate_snoc,List.append_assoc,List.singleton_append] using he.seq (hm.seq (ih (false::l)))

theorem allot_eval (s : Store r) {i j : Fin r} (hij : i ≠ j) (scale : ℕ) (a b l : List Bool) :
    Eval (allot i j scale) ((s.setHead (.work i) ⟨a,b⟩).setHead (.work j) ⟨l,[]⟩) []
      ((s.setHead (.work i) ⟨b.reverse++a,[]⟩).setHead (.work j)
        ⟨List.replicate (b.length*scale) false ++ l,[]⟩) := by
  have h' : (Head.work i : Head r) ≠ .work j := fun e => hij (Head.work.inj e)
  have split_replicate (k t : ℕ) : List.replicate (k+t) false =
      List.replicate k false ++ List.replicate t false := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]; rfl
  induction b generalizing a l with
  | nil =>
    simp only [allot,List.reverse_nil,List.nil_append,List.length_nil,zero_mul,List.replicate_zero]
    exact .stop (by simp [Test.eval,Store.get_setHead_other _ _ _ _ h',Tape.endmark])
  | cons x b ih =>
    have hg := grows_eval (s.setHead (.work i) ⟨a,x::b⟩) j scale l
    have hm := move_eval ((s.setHead (.work i) ⟨a,x::b⟩).setHead (.work j)
      ⟨List.replicate scale false ++ l,[]⟩) (.work i) .right
    rw [Store.get_setHead_other _ _ _ _ h',Store.get_setHead,Side.move,Tape.rightStep] at hm
    rw [Store.setHead_comm _ (.work j) (.work i) _ _ (Ne.symm h'),Store.setHead_setHead] at hm
    have hn := ih (x::a) (List.replicate scale false ++ l)
    have hb : (.not (.endmark (.work i)) : Test r).eval ((s.setHead (.work i) ⟨a,x::b⟩).setHead (.work j) ⟨l,[]⟩) = true := by
      simp [Test.eval,Store.get_setHead_other _ _ _ _ h',Tape.endmark]
    simpa only [allot,List.length_cons,Nat.succ_mul,split_replicate,List.reverse_cons,List.append_assoc,List.singleton_append] using
      Eval.again hb (hg.seq hm) hn

theorem allocate_eval (s : Store r) {i j : Fin r} (hij : i ≠ j) (scale : ℕ) (bits : List Bool) :
    Eval (allocate i j scale) ((s.setHead (.work i) (Tape.start bits)).setHead (.work j) (Tape.start [])) []
      ((s.setHead (.work i) (Tape.start bits)).setHead (.work j)
        (Tape.start (List.replicate (bits.length*scale) false))) := by
  have h' : (Head.work i : Head r) ≠ .work j := fun e => hij (Head.work.inj e)
  let u := s.setHead (.work i) ⟨bits.reverse,[]⟩
  let v : Tape := ⟨List.replicate (bits.length*scale) false,[]⟩
  have ha := allot_eval s hij scale [] bits []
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

end Macro
end Grid.Closed
