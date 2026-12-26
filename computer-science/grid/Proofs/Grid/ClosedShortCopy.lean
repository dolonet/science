import Grid.ClosedPower

/-! Lift the bootstrap's canonical short word into a padded machine
register while preserving its exact numeric value and the source. -/
namespace Grid.Closed.Macro
open Code CircuitTape

theorem copyTail_prefix (s : Store r) (h : Head r) (j : Fin r) (hd : h ≠ .work j)
    (a b c d rest : List Bool) (hc : b.length = d.length) :
    Eval (copyTail h j) ((s.setHead h ⟨a,b⟩).setHead (.work j) ⟨c,d++rest⟩) []
      ((s.setHead h ⟨b.reverse++a,[]⟩).setHead (.work j) ⟨b.reverse++c,rest⟩) := by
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
      have ht : h.get (u.setHead (.work j) ⟨c,y::(d++rest)⟩) = ⟨a,x::b⟩ := by
        simp [Store.get_setHead_other _ _ _ _ hd,u]
      have hp := copyBit_eval (u.setHead (.work j) ⟨c,y::(d++rest)⟩) h j
      simp only [ht,Tape.bit,List.headD_cons,Store.work_setHead_work,Tape.put,Store.setHead_setHead] at hp
      have hm := move_eval (u.setHead (.work j) ⟨c,x::(d++rest)⟩) h .right
      rw [Store.get_setHead_other _ _ _ _ hd] at hm
      simp only [u,Store.get_setHead,Side.move,Tape.rightStep] at hm
      rw [Store.setHead_comm _ (.work j) h _ _ hd.symm,Store.setHead_setHead] at hm
      have hn := move_eval ((s.setHead h ⟨x::a,b⟩).setHead (.work j) ⟨c,x::(d++rest)⟩) (.work j) .right
      simp only [Store.get_setHead,Side.move,Tape.rightStep,Store.setHead_setHead] at hn
      have hh := ih (x::a) (x::c) d (by simpa using hc)
      have hb : (.not (.endmark h) : Test r).eval (u.setHead (.work j) ⟨c,y::(d++rest)⟩) = true := by
        simp [Test.eval,ht,Tape.endmark]
      simpa only [copyTail,u,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append] using
        Eval.again hb (hp.seq (hm.seq hn)) hh

theorem copy_prefix (s : Store r) (h : Head r) (j : Fin r) (hd : h ≠ .work j)
    (b d rest : List Bool) (hc : b.length = d.length) :
    Eval (copy h j) ((s.setHead h (Tape.start b)).setHead (.work j) (Tape.start (d++rest))) []
      ((s.setHead h (Tape.start b)).setHead (.work j) (Tape.start (b++rest))) := by
  have hc' := copyTail_prefix s h j hd [] b [] d rest hc
  simp only [List.append_nil] at hc'
  have hr := rewind_eval ((s.setHead h ⟨b.reverse,[]⟩).setHead (.work j) ⟨b.reverse,rest⟩) h
  simp only [Store.get_setHead_other _ _ _ _ hd,Store.get_setHead,Tape.bits,List.reverse_reverse,List.append_nil] at hr
  rw [Store.setHead_comm _ (.work j) h _ _ hd.symm,Store.setHead_setHead] at hr
  have hj := rewind_eval ((s.setHead h (Tape.start b)).setHead (.work j) ⟨b.reverse,rest⟩) (.work j)
  simp only [Store.get_setHead,Tape.bits,List.reverse_reverse,Store.setHead_setHead] at hj
  exact hc'.seq (hr.seq hj)

theorem copyShort_eval (s : Store r) {i j : Fin r} (h : i ≠ j) (a b : List Bool) (hl : a.length ≤ b.length) :
    Eval (copyShort i j) ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) []
      ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start (a++List.replicate (b.length-a.length) false))) := by
  have he := erase_eval (s.setHead (.work i) (Tape.start a)) j b
  have hC := copy_prefix s (.work i) j (fun e => h (Head.work.inj e)) a
    (List.replicate a.length false) (List.replicate (b.length-a.length) false) (by simp)
  have hrepl (k l : ℕ) : List.replicate k false ++ List.replicate l false = List.replicate (k+l) false := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [List.replicate_succ,List.cons_append,Nat.succ_add] using congrArg (List.cons false) ih
  rw [hrepl,Nat.add_sub_of_le hl] at hC
  exact he.seq hC

end Grid.Closed.Macro

namespace Grid.Closed.Register
open Code Macro CircuitTape ScanDigits

theorem prefixBy_changes (input : Tape) (w k : ℕ) (v : Values r) (hv : Fits v w) {i j : Fin r}
    (hd : i ≠ j) (hk : k ≤ w) (hm : v j = 2^k-1) :
    Changes (prefixBy i j) input w v (encode k (v i)) v := by
  let x := (digits w (v i)).take k
  let y := (digits w (v i)).drop k
  let mask := List.replicate (w-k) false
  have hx : x.length = k := by simp [x,min_eq_left hk]
  have hy : x++y = digits w (v i) := List.take_append_drop ..
  have hM : List.replicate x.length true ++ mask = digits w (v j) := by
    apply digits_of_value
    · simp [hx,mask,Nat.add_sub_of_le hk]
    · rw [little_pad,hx,hm]
      have he := all_true_value k
      omega
  have hp := prefixBy_eval (bank input w v) hd x y mask (by cases hh : w-k <;> simp [mask,hh])
  dsimp only at hp
  rw [hx] at hM
  rwa [hx,hy,hM,digits_value _ _ (hv i),setWord_eq (bank_AtWord input w v i),setWord_eq (bank_AtWord input w v j)] at hp

end Grid.Closed.Register
