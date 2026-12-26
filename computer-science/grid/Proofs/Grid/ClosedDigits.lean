import Grid.ClosedPrint

/-! Exact most-significant-bit output from the padded little-endian work
word. A ruler has one true cell per requested digit and a false or blank
stop. Both heads return to the start of their blocks. -/
namespace Grid.Closed.Macro
open Code CircuitTape ScanDigits

theorem prefixForward_eval (s : Store r) {i j : Fin r} (h : i ≠ j)
    (a xs rest c mask : List Bool) (hm : mask.headD false = false) :
    Eval (prefixForward i j) ((s.setHead (.work i) ⟨a,xs++rest⟩).setHead (.work j)
        ⟨c,List.replicate xs.length true ++ mask⟩) []
      ((s.setHead (.work i) ⟨xs.reverse++a,rest⟩).setHead (.work j)
        ⟨List.replicate xs.length true ++ c,mask⟩) := by
  have hd : (Head.work i : Head r) ≠ .work j := fun e => h (Head.work.inj e)
  induction xs generalizing a c with
  | nil => exact .stop (by simpa only [Test.eval,Store.get_setHead,Tape.bit] using hm)
  | cons x xs ih =>
    let t : Tape := ⟨c,true::(List.replicate xs.length true ++ mask)⟩
    have hp := move_eval ((s.setHead (.work i) ⟨a,x::(xs++rest)⟩).setHead (.work j) t) (.work i) .right
    simp only [Store.get_setHead_other _ _ _ _ hd,Store.get_setHead,Side.move,Tape.rightStep] at hp
    rw [Store.setHead_comm _ (.work j) (.work i) _ _ hd.symm,Store.setHead_setHead] at hp
    have hq := move_eval ((s.setHead (.work i) ⟨x::a,xs++rest⟩).setHead (.work j) t) (.work j) .right
    simp only [t,Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hq
    have hl : Eval (prefixForward i j) ((s.setHead (.work i) ⟨x::a,xs++rest⟩).setHead (.work j)
        ⟨true::c,List.replicate xs.length true ++ mask⟩) []
      ((s.setHead (.work i) ⟨xs.reverse++x::a,rest⟩).setHead (.work j)
        ⟨List.replicate (xs.length+1) true ++ c,mask⟩) := by
      rw [replicate_snoc,List.append_assoc]
      exact ih (x::a) (true::c)
    have he : (Test.bit (.work j)).eval ((s.setHead (.work i) ⟨a,x::(xs++rest)⟩).setHead (.work j) t) = true := by
      simp [Test.eval,Tape.bit,t]
    simpa only [prefixForward,t,List.length_cons,List.replicate_succ,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append] using Eval.again he (hp.seq hq) hl

theorem prefixBackward_eval (s : Store r) {i j : Fin r} (h : i ≠ j)
    (a b c d : List Bool) (hc : a.length = c.length) :
    Eval (prefixBackward i j) ((s.setHead (.work i) ⟨a,b⟩).setHead (.work j) ⟨c,d⟩) a
      ((s.setHead (.work i) (Tape.start (a.reverse++b))).setHead (.work j) (Tape.start (c.reverse++d))) := by
  have hd : (Head.work i : Head r) ≠ .work j := fun e => h (Head.work.inj e)
  induction c generalizing a b d with
  | nil =>
    have ha : a = [] := by simpa using hc
    subst a
    exact .stop (by simp [Test.eval,Tape.first])
  | cons y c ih =>
    cases a with
    | nil => simp at hc
    | cons x a =>
      have hp := move_eval ((s.setHead (.work i) ⟨x::a,b⟩).setHead (.work j) ⟨y::c,d⟩) (.work i) .left
      simp only [Store.get_setHead_other _ _ _ _ hd,Store.get_setHead,Side.move,Tape.leftStep] at hp
      rw [Store.setHead_comm _ (.work j) (.work i) _ _ hd.symm,Store.setHead_setHead] at hp
      have hq := move_eval ((s.setHead (.work i) ⟨a,x::b⟩).setHead (.work j) ⟨y::c,d⟩) (.work j) .left
      simp only [Store.get_setHead,Side.move,Tape.leftStep,Store.setHead_setHead] at hq
      have he := emitBit_eval ((s.setHead (.work i) ⟨a,x::b⟩).setHead (.work j) ⟨c,y::d⟩) (.work i)
      simp only [Store.get_setHead_other _ _ _ _ hd,Store.get_setHead,Tape.bit,List.headD_cons] at he
      have hh := ih a (x::b) (y::d) (by simpa using hc)
      simpa only [prefixBackward,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using
        (Eval.again (b := .not (.first (.work j))) (by simp [Test.eval,Tape.first]) (hp.seq (hq.seq he)) hh)

theorem encode_little (x y : List Bool) : encode x.length (littleValue (x++y)) = x.reverse := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have hv (k : ℕ) : (b.toNat+2*k)/2 = k ∧ decide ((b.toNat+2*k)%2 = 1) = b := by
      cases b <;> simp [Bool.toNat]; omega
    obtain ⟨hq,hr⟩ := hv (littleValue (x++y))
    rw [show (b::x)++y = b::(x++y) from rfl]
    simp only [List.length_cons,encode,littleValue,List.reverse_cons]
    rw [hq,hr,ih]

theorem prefixBy_eval (s : Store r) {i j : Fin r} (h : i ≠ j) (x y mask : List Bool)
    (hm : mask.headD false = false) :
    let u := (s.setHead (.work i) (Tape.start (x++y))).setHead (.work j)
      (Tape.start (List.replicate x.length true ++ mask))
    Eval (prefixBy i j) u (encode x.length (littleValue (x++y))) u := by
  have hp := prefixForward_eval s h [] x y [] mask hm
  simp only [List.append_nil] at hp
  have hq := prefixBackward_eval s h x.reverse y (List.replicate x.length true) mask (by simp)
  simp only [List.reverse_reverse,List.reverse_replicate] at hq
  rw [encode_little]
  exact hp.seq hq

end Grid.Closed.Macro
