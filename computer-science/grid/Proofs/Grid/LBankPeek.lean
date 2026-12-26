import Grid.LBankDigits

/-! Indexed access to the short packet. Each shift discards one
low bit, including after the packet has been exhausted. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

open CircuitTape
def shiftStep (b : ℕ) : Script r := halve (b+1) ≫ₛ decrement (reg b)

theorem shift_loop (src : Tape) {w : ℕ} (hw : 2 < 2^w) (hb : b+2 < r) (v : File r)
    (hv : Fits v w) (xs : List Bool) (hx : v (reg (b+1)) = littleValue xs) :
    ∃ u : File r, Fits u w ∧ Same b v u ∧
      u (reg (b+1)) = littleValue (xs.drop (v (reg b))) ∧
      Iterations (reg b) (shiftStep b) (bank src w v) [] (bank src w u) := by
  generalize he : v (reg b) = n
  induction n generalizing v xs with
  | zero =>
    exact ⟨v,hv,Same.refl _ _,by simpa using hx,
      .stop (bank_AtWord ..) (by rw [digits_value _ _ (hv _),he])⟩
  | succ n ih =>
    obtain ⟨z,hz,hs,ho,hE⟩ := halve_spec src v hw hv hb
    have hh := hs b (by omega)
    have hne := reg_ne (show b+1 < r by omega) (show b < r by omega) (by omega)
    let t := Function.update z (reg b) (z (reg b)-1)
    have ht : Fits t w := updates_fit hz _ _ ((Nat.sub_le ..).trans_lt (hz _))
    have ht1 : t (reg (b+1)) = littleValue xs.tail := by
      simp [t,hne,ho,hx]
      cases xs with
      | nil => rfl
      | cons a xs => cases a <;> simp [littleValue]; omega
    have ht0 : t (reg b) = n := by simp [t,hh,he]
    obtain ⟨u,hu,hp',ho',H⟩ := ih t ht _ ht1 ht0
    refine ⟨u,hu,((hs.down (by omega : b ≤ b+1)).trans
      (Same.write z (by omega : b < r) le_rfl _)).trans hp',?_,?_⟩
    · rw [ho']; cases xs <;> simp
    · exact .step (bank_AtWord ..) (by rw [digits_value _ _ (hv _),he]; omega)
        (hE.seq (dec_changes src w z hz _)) H

def peek (b j : ℕ) : Script r :=
  copyLimited (reg j) (reg (b+1)) ≫ₛ repeatPositive (reg b) (shiftStep b) ≫ₛ takeBit b

theorem peek_spec (src : Tape) {w : ℕ} (hw : 2 < 2^w) (hb : b+2 < r) (v : File r)
    (hv : Fits v w) {j : ℕ} (hj : j < b) (xs : List Bool) (hx : v (reg j) = littleValue xs) :
    Writes (peek b j) src w b v (Grid.Register.bit xs (v (reg b))).toNat := by
  have hn := reg_ne (show j < r by omega) (show b+1 < r by omega) (by omega)
  let z := Function.update v (reg (b+1)) (v (reg j))
  have hz : Fits z w := updates_fit hv _ _ (hv _)
  have h1 : Same (b+1) v z := Same.write _ (by omega) le_rfl _
  obtain ⟨u,hu,hs,ho,hE⟩ := shift_loop src hw hb z hz xs (by simp [z,hx])
  rw [h1 b (by omega)] at ho
  have hwp : 0 < w := by by_contra he; rw [show w = 0 by omega] at hw; simp at hw
  obtain ⟨t,ht,ht',htb,hb'⟩ := takeBit_spec src u hwp hu (show b < r by omega)
  refine ⟨t,ht,((h1.down (by omega : b ≤ b+1)).trans hs).trans ht',?_,
    (copy_changes src w v hn).seq (hE.eval.seq hb')⟩
  rw [htb,ho,Grid.Register.bit,← Tape.walkRight_start (v (reg b)) xs,Tape.start,Tape.walkRight_layout]
  change _ = ((xs.drop (v (reg b))).head?.getD false).toNat
  cases xs.drop (v (reg b)) with
  | nil => rfl
  | cons a _ => cases a <;> simp [littleValue]

end Grid.LBank
