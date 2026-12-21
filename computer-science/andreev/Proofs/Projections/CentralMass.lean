import CubeDegree

namespace Andreev.Modular

private theorem central_square_bound (m : ℕ) : (m + 1) * (Nat.centralBinom m)^2 ≤ (4^m)^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left (c := (m+1)^2) _ (by positivity)
    calc
      (m+1)^2 * ((m+1+1) * (Nat.centralBinom (m+1))^2) =
          (m+2) * ((m+1) * Nat.centralBinom (m+1))^2 := by ring
      _ = (m+2) * (2 * (2*m+1))^2 * (Nat.centralBinom m)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16*(m+1)^3) * (Nat.centralBinom m)^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = ((m+1)^2 * 16) * ((m+1) * (Nat.centralBinom m)^2) := by ring
      _ ≤ ((m+1)^2 * 16) * (4^m)^2 := Nat.mul_le_mul_left _ ih
      _ = (m+1)^2 * (4^(m+1))^2 := by rw [pow_succ]; ring

theorem odd_central (m d : ℕ) (h : 16 * (d + 1)^2 ≤ m + 1) :
    4 * d * Nat.choose (2 * m + 1) m ≤ 2^(2 * m + 1) := by
  have hchoose : Nat.choose (2 * m + 1) m ≤ 2 * Nat.centralBinom m := by
    rw [← Nat.choose_symm_half, Nat.choose_succ_succ', two_mul (Nat.centralBinom m)]
    exact Nat.add_le_add (Nat.choose_le_centralBinom m m)
      (Nat.choose_le_centralBinom (m + 1) m)
  have hd : 16 * d^2 ≤ m + 1 := by
    calc
      16 * d^2 ≤ 16 * (d + 1)^2 := by gcongr; omega
      _ ≤ m + 1 := h
  have hmass : 4 * d * Nat.centralBinom m ≤ 4^m := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      (4 * d * Nat.centralBinom m)^2 = (16 * d^2) * (Nat.centralBinom m)^2 := by ring
      _ ≤ (m + 1) * (Nat.centralBinom m)^2 := Nat.mul_le_mul_right _ hd
      _ ≤ (4^m)^2 := central_square_bound m
  calc
    4 * d * Nat.choose (2 * m + 1) m ≤ 4 * d * (2 * Nat.centralBinom m) :=
      Nat.mul_le_mul_left _ hchoose
    _ = (4 * d * Nat.centralBinom m) * 2 := by ring
    _ ≤ 4^m * 2 := Nat.mul_le_mul_right _ hmass
    _ = 2^(2 * m + 1) := by rw [pow_succ, pow_mul]; rfl

theorem odd_band (m d i : ℕ) (h : 16 * (d + 1)^2 ≤ m + 1) :
    4 * d * Nat.choose (2 * m + 1) i ≤ 2^(2 * m + 1) := by
  have hi := Nat.choose_le_middle i (2 * m + 1)
  have hmid : (2 * m + 1) / 2 = m := by omega
  rw [hmid] at hi
  exact (Nat.mul_le_mul_left _ hi).trans (odd_central m d h)

end Andreev.Modular

#print axioms Andreev.Modular.odd_central
#print axioms Andreev.Modular.odd_band
