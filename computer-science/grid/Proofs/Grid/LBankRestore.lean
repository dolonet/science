import Grid.LBankFill

/-! Recover the initial fixed-width bank from the one short register. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def restore (i j : Fin r) : Code r := copyShort i j ≫ₛ align j i

theorem restore_eval (src : Tape) {w : ℕ} (a : List Bool) (ha : a.length ≤ w)
    {i j : Fin r} (h : i ≠ j) :
    Eval (restore i j) ((bank src w (fun _ => 0)).setHead (.work i) (.start a)) []
      (bank src w (Function.update (fun _ => 0) j (CircuitTape.littleValue a))) := by
  let s := bank (r:=r) src w (fun _ => 0)
  let t := s.setHead (.work i) (.start a)
  have hz : AtWord t j (digits w 0) := by
    simp only [AtWord,t,Store.setHead,Store.work_replace_other _ _ _ _ h.symm]; rfl
  have hh : a.length ≤ (digits w 0).length := by simpa
  have hc := copyShort_eval s h a _ hh
  have h0 := setWord_eq hz
  change t.setHead _ _ = t at h0
  have hd : a ++ List.replicate ((digits w 0).length-a.length) false =
      digits w (CircuitTape.littleValue a) := by
    apply digits_of_value
    · simp; omega
    · exact little_pad _ _
  rw [h0,hd] at hc
  let d := digits w (CircuitTape.littleValue a)
  have he := align_eval s h.symm d a (by simpa [d])
  have heq : List.replicate d.length false = digits w 0 :=
    digits_of_value (by simp [d]) (little_zeros _)
  rw [heq,Store.setHead_comm s (.work j) (.work i) _ _ (by exact fun e => h.symm (Head.work.inj e)),
    Store.setHead_comm s (.work j) (.work i) _ _ (by exact fun e => h.symm (Head.work.inj e)),
    setWord_eq (bank_AtWord src w (fun _ : Fin r => 0) i)] at he
  rw [bank_set] at he
  exact hc.seq he

end Grid.LBank
