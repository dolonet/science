import Grid.LBankPeek
import Grid.RSpaceAccess

/-! Indexed input lookup saturates at the right marker and restores
the read head, including on an empty bit string. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def inputAt (b : ℕ) : Script r :=
  seekInputBy (reg b) (tmp 0) ≫ₛ
    .branch (.bit .input) (install (reg b) 1) (install (reg b) 0) ≫ₛ rewind .input

theorem input_spec (x : List Bool) {w : ℕ} (hw : 0 < w) (hb : b < r) (v : File r)
    (hv : Fits v w) : Writes (inputAt b) (Tape.start x) w b v
      (Grid.Register.bit x (v (reg b))).toNat := by
  let src := Tape.start x
  let n := v (reg b)
  let t := Tape.walkRight n src
  let z := Function.update v (tmp 0) 0
  let a := Grid.Register.bit x n
  let u := Function.update z (reg b) a.toNat
  have ht : t.bits = x := by simp [t,src,Tape.start,Tape.walkRight_layout,Tape.bits]
  have hs : Same b v z := by intro i _; simp [z,reg_tmp]
  have hbit : (Test.bit .input).eval (bank t w z) = a := by
    change t.right.headD false = (x.get? n).getD false
    rw [← Tape.walkRight_start]
    change t.right.headD false = t.right.head?.getD false
    cases t.right <;> rfl
  have he : Eval (.branch (.bit .input) (install (reg b) 1) (install (reg b) 0))
      (bank t w z) [] (bank t w u) := by
    dsimp only [u]
    cases ha : a with
    | false => exact .no (hbit.trans ha) (install_changes t w z _ 0 (Nat.two_pow_pos w))
    | true => exact .yes (hbit.trans ha) (install_changes t w z _ 1 (below_pow _ hw))
  have hr : Eval (rewind .input) (bank t w u) [] (bank src w u) := by
    have H := rewind_eval (bank t w u) .input
    simp only [Head.get,bank,ht] at H
    exact H
  have hz : Fits z w := updates_fit hv _ _ (Nat.two_pow_pos w)
  have hf := (flag_lt_two a).trans_le (below_pow _ hw)
  refine ⟨u,updates_fit hz _ _ hf,hs.trans (Same.write z hb le_rfl _),by simp [u,a,n],?_⟩
  exact (seekInputBy_eval src w v hv (reg_tmp b 0)).seq (he.seq hr)

end Grid.LBank
