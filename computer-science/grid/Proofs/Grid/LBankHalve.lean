import Grid.LBankOperation

/-! Division of a register by two, with space for its fixed divisor.
The low bit can also be emitted into the preceding register. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def halve (b : ℕ) : Script r :=
  install (reg (b+1)) 2 ≫ₛ divMod false b (b+1)

theorem halve_spec (src : Tape) (v : File r) {w : ℕ} (h : 2 < 2^w) (hv : Fits v w)
    (hb : b+1 < r) :
    Writes (halve b) src w b v (v (reg b)/2) := by
  have hw : 0 < w := by by_contra he; rw [show w = 0 by omega] at h; simp at h
  let z := Function.update v (reg (b+1)) 2
  have hz : Fits z w := updates_fit hv _ _ h
  have he : z (reg b) = v (reg b) := Same.write v hb (le_refl _) 2 b (by omega)
  have he' : z (reg (b+1)) = 2 := by simp [z]
  obtain ⟨u,hu,hs,hq,hE⟩ := divMod_spec false b (b+1) src w z hw hz (by omega)
    ((Nat.div_le_self ..).trans_lt (hz _))
  rw [he,he'] at hq
  exact ⟨u,hu,(Same.write _ hb (by omega : b ≤ b+1) _).trans hs,hq,
    (install_changes src w v (reg (b+1)) 2 h).seq hE⟩

def takeBit (b : ℕ) : Script r :=
  .branch (.bit (.work (reg (b+1)))) (install (reg b) 1) (install (reg b) 0)

theorem takeBit_spec (src : Tape) (v : File r) {w : ℕ} (hw : 0 < w) (hv : Fits v w) (hb : b < r) :
    Writes (takeBit b) src w b v (v (reg (b+1)) % 2) := by
  have hm : 1 < 2^w := below_pow w hw
  have hf : v (reg (b+1)) % 2 < 2^w := by omega
  have hb' : (Test.bit (.work (reg (b+1)))).eval (bank src w v) =
      (v (reg (b+1))).testBit 0 := by
    cases w with
    | zero => omega
    | succ w => simp [Test.eval,Head.get,bank,Tape.start,Tape.bit,digits,List.range_succ_eq_map]
  have hbit := lowBits_value (v (reg (b+1))) 1
  change (v (reg (b+1)) |>.testBit 0).toNat + 2 * 0 = v (reg (b+1)) % 2 at hbit
  refine ⟨_,updates_fit hv (reg b) _ hf,Same.write _ hb le_rfl _,by simp,?_⟩
  cases h : (v (reg (b+1))).testBit 0
  · rw [h] at hbit
    apply Eval.no (hb'.trans h)
    simpa [← hbit] using install_changes src w v (reg b) 0 (Nat.two_pow_pos w)
  · rw [h] at hbit
    apply Eval.yes (hb'.trans h)
    simpa [← hbit] using install_changes src w v (reg b) 1 hm

end Grid.LBank
