import Grid.ClosedGraphDigit

/-! Relate the quotient-and-remainder computation on the ordinary tape
to the original indexed tape encoding, including the digit at either end. -/
namespace Grid.Closed.Graph
open LogGraph

private theorem cut_digit (a m l k : ℕ) (ha : 0 < a) (hk : k < l) :
    (m%a^l/a^k)%a = (m/a^k)%a := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  have he : a^l = a^k*(a*a^j) := by
    rw [hj,pow_add,Nat.pow_succ,Nat.mul_assoc]
  let q := m/a^l
  let r := m%a^l
  have hw : m = r+a^k*(a*(a^j*q)) := by
    calc
      m = r+a^l*q := (Nat.mod_add_div m (a^l)).symm
      _ = _ := by rw [he,Nat.mul_assoc,Nat.mul_assoc]
  change (r/a^k)%a = (m/a^k)%a
  rw [hw,Nat.add_mul_div_left _ _ (Nat.pow_pos ha),Nat.add_mul_mod_self_left]

theorem numeric_digit (a : ℕ) (ha : 0 < a) (l : ℕ) (t : Fin (a^l)) (i : Fin l) :
    (readDigit a l t i).val = (t.val/a^(l-1-i.val))%a := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    let p : Fin a × Fin (a^l) := finProdFinEquiv.symm (finCongr (pow_succ' a l) t)
    have hp : p.1.val = t.val/a^l := rfl
    have hl : p.2.val = t.val%a^l := rfl
    cases i using Fin.cases with
    | zero =>
      change p.1.val = (t.val/a^l)%a
      rw [← hp,Nat.mod_eq_of_lt p.1.isLt]
    | succ i =>
      change (readDigit a l p.2 i).val = (t.val/a^((l+1)-1-(i.val+1)))%a
      rw [ih,hl]
      have h : (l+1)-1-(i.val+1) = l-1-i.val := by omega
      rw [h]
      apply cut_digit a t.val l (l-1-i.val) ha
      have := i.isLt
      omega

end Grid.Closed.Graph
