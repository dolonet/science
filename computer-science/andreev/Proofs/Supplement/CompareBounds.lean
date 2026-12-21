import LiteralInterpolation

/-! The new integer inequality implies every subcube collision bound. -/
namespace DG29.Literal

theorem dominates_collisions {H k l m : ℕ} (hH : 1 ≤ H)
    (bound : 2^(l+m) ≤ (2*H)^(k+1)) :
    l*2^m ≤ H*(l+(2^m-1)*k) := by
  by_cases hm : 2^m ≤ H
  · exact (Nat.mul_le_mul_left l hm).trans (by rw [mul_comm l]; exact Nat.mul_le_mul_left H (Nat.le_add_right _ _))
  have hl : l ≤ H*k := by
    by_contra! h
    have hh : 2*H ≤ 2^H := by
      have hh := Nat.lt_pow_self (by decide : 1 < 2) (H-1)
      calc
        _ ≤ 2 * 2^(H-1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hH]
    apply (not_lt.mpr bound)
    calc
      _ = (2*H)^k * (2*H) := pow_succ _ _
      _ ≤ (2^H)^k * (2*H) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
      _ = 2^(H*k+1)*H := by rw [← pow_mul,pow_succ,mul_assoc]
      _ < 2^(H*k+1)*2^m := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ 2^(l+m) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  calc
    _ = l + (2^m-1)*l := by
      conv_lhs => rw [mul_comm,← Nat.sub_add_cancel hpos]
      ring
    _ ≤ H*l + (2^m-1)*(H*k) := Nat.add_le_add (by simpa using Nat.mul_le_mul_right l hH)
      (Nat.mul_le_mul_left _ hl)
    _ = _ := by ring

#print axioms dominates_collisions
end DG29.Literal
