import WidthBits

namespace Andreev.Bit

theorem bitCarry_le (n b j : ℕ) : bitCarry n b j ≤ b := by
  induction j with
  | zero => exact Nat.zero_le b
  | succ j ih =>
    have h : (if digitBit n j then b else 0) ≤ b := by
      cases digitBit n j <;> simp
    rw [bitCarry]
    apply Nat.div_le_of_le_mul
    simpa [two_mul] using Nat.add_le_add ih h

private theorem div_pow_split (n j : ℕ) :
    n / 2 ^ j = 2 * (n / 2 ^ j / 2) + (if digitBit n j then 1 else 0) := by
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;>
    simpa [digitBit, h] using (Nat.div_add_mod (n / 2 ^ j) 2).symm

private theorem mul_add_carry_split (n b j c : ℕ) :
    (n / 2 ^ j) * b + c =
      2 * ((n / 2 ^ j / 2) * b) + (c + (if digitBit n j then b else 0)) := by
  calc
    (n / 2 ^ j) * b + c =
        (2 * (n / 2 ^ j / 2) + (if digitBit n j then 1 else 0)) * b + c :=
      congrArg (fun x => x * b + c) (div_pow_split n j)
    _ = _ := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      cases h : digitBit n j <;> simp [h, Nat.add_comm]

/-- After discarding the low input bits, the quotient includes their carry. -/
private theorem div_mul_eq_add_carry (n b j : ℕ) :
    (n * b) / 2 ^ j = (n / 2 ^ j) * b + bitCarry n b j := by
  induction j with
  | zero => simp [bitCarry]
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih,
      mul_add_carry_split, Nat.mul_add_div (by decide : 2 > 0), bitCarry]

theorem digitBit_mul (n b j : ℕ) :
    digitBit (n * b) j =
      decide ((bitCarry n b j + (if digitBit n j then b else 0)) % 2 = 1) := by
  change decide ((n * b) / 2 ^ j % 2 = 1) = _
  rw [div_mul_eq_add_carry, mul_add_carry_split]
  simp [Nat.add_mod]

#print axioms bitCarry_le
#print axioms digitBit_mul

end Andreev.Bit
