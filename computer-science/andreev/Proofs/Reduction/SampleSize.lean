import Mathlib.Data.Nat.Log

namespace Andreev.Network

def sampleSize (D q : ℕ) : ℕ :=
  2 * ((D + 1) * (Nat.log 2 q + 1))

theorem sampleSize_few (D q : ℕ) :
    q ^ (D + 1) * 2 ^ sampleSize D q < 3 ^ sampleSize D q := by
  let n := (D + 1) * (Nat.log 2 q + 1)
  have hn : n ≠ 0 :=
    (Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos (Nat.log 2 q))).ne'
  have hq : q ^ (D + 1) ≤ 2 ^ n := by
    dsimp [n]
    rw [Nat.mul_comm (D + 1), Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) q).le _
  change q ^ (D + 1) * 2 ^ (2 * n) < 3 ^ (2 * n)
  rw [Nat.pow_mul 2 2 n, Nat.pow_mul 3 2 n]
  calc
    q ^ (D + 1) * (2 ^ 2) ^ n ≤ 2 ^ n * (2 ^ 2) ^ n :=
      Nat.mul_le_mul_right _ hq
    _ = 8 ^ n := by rw [← Nat.mul_pow]
    _ < 9 ^ n := Nat.pow_lt_pow_left (by decide) hn

theorem sampleSize_le {D q : ℕ} (h : 2 ≤ q) :
    sampleSize D q ≤ 4 * (D + 1) * Nat.log 2 q := by
  have hlog : 1 ≤ Nat.log 2 q := Nat.log_pos (by decide) h
  have hsum : Nat.log 2 q + 1 ≤ 2 * Nat.log 2 q := by
    rw [Nat.two_mul]
    exact Nat.add_le_add_left hlog _
  calc
    sampleSize D q ≤ 2 * ((D + 1) * (2 * Nat.log 2 q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
    _ = (2 * 2) * (D + 1) * Nat.log 2 q := by ac_rfl
    _ = 4 * (D + 1) * Nat.log 2 q := rfl

end Andreev.Network

#print axioms Andreev.Network.sampleSize_few
#print axioms Andreev.Network.sampleSize_le
