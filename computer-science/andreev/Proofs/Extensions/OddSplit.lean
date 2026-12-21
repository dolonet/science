import LaneSites

namespace Andreev.OddPack

open Andreev.Bit

theorem odd_split {a d p : ℕ} (mode : a = 1 ∨ a = 2)
    (room : 2^65 * 2^d ≤ p^a) :
    let b := if a = 1 then d else (d+1)/2
    let H := 2^b
    let T := 2^(d-b)
    H*T = 2^d ∧ 0 < T ∧ T ≤ H ∧ (a = 1 → T = 1) ∧
      2^32 * H ≤ p ∧ 16 * packSlots d + 1 ≤ b + 32 := by
  intro b H T
  have hb : b ≤ d := by
    by_cases ha : a = 1 <;> simp [b, ha]
    all_goals omega
  have hhalf : (d+1)/2 ≤ b := by
    by_cases ha : a = 1 <;> simp [b, ha]
    all_goals omega
  have hdigit : H^a ≤ 2 * 2^d := by
    have hexponent : b * a ≤ d+1 := by
      rcases mode with ha | ha <;> simp [b, ha]
      all_goals omega
    change ((2 : ℕ)^b)^a ≤ 2 * 2^d
    rw [← pow_mul]
    calc
      (2 : ℕ)^(b*a) ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) hexponent
      _ = 2 * 2^d := by rw [pow_succ, Nat.mul_comm]
  have hscale : ((2 : ℕ)^32)^a ≤ 2^64 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hchar : 2^32 * H ≤ p := by
    apply (Nat.pow_le_pow_iff_left (by omega : a ≠ 0)).mp
    rw [mul_pow]
    calc
      ((2 : ℕ)^32)^a * H^a ≤ 2^64 * (2 * 2^d) :=
        Nat.mul_le_mul hscale hdigit
      _ = 2^65 * 2^d := by rw [← mul_assoc, ← pow_succ]
      _ ≤ p^a := room
  refine ⟨?_, ?_, ?_, ?_, hchar, ?_⟩
  · dsimp [H, T]
    rw [← pow_add, Nat.add_sub_of_le hb]
  · dsimp [T]
    positivity
  · exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : d-b ≤ b)
  · intro ha
    simp [b, ha, T]
  · unfold packSlots
    omega

end Andreev.OddPack

#print axioms Andreev.OddPack.odd_split
