import Cutoff
import Mathlib.Data.Nat.Log

namespace Andreev.Routing

open DG285.Plane

private theorem sixth_power_le_two_pow (k : ℕ) (hk : 64 ≤ k) : (k + 1)^6 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 16 * (k + 1 + 1) ≤ 17 * (k + 1) := by omega
    have hscale : 16^6 * (k + 1 + 1)^6 ≤ 17^6 * (k + 1)^6 := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hstep 6
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16^6)
    calc
      16^6 * (k + 1 + 1)^6 ≤ 17^6 * (k + 1)^6 := hscale
      _ ≤ (16^6 * 2) * (k + 1)^6 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ (16^6 * 2) * 2^k := Nat.mul_le_mul_left _ ih
      _ = 16^6 * 2^(k + 1) := by rw [pow_succ 2 k]; ac_rfl

/-- A fourth-power lower bound on the field size gives room for any fixed coefficient. -/
theorem johnson_room_for (C : ℕ) : ∃ A : ℕ, ∀ n p : ℕ,
    A * (n + 1)^4 ≤ p → ∃ L : ℕ,
    1 ≤ L ∧ p ≤ 2^L ∧ (C * (n + 1) * L)^2 ≤ p ∧
      C * (n + 1) * L ≤ johnson p ∧ johnson p ≤ p / 3 := by
  let B := (4 * C^2)^2
  let A := 2^64 + B
  refine ⟨A, fun n p hp => ?_⟩
  have hn : 0 < (n + 1)^4 := pow_pos (Nat.succ_pos n) 4
  have hlarge : 2^64 ≤ p := calc
    2^64 ≤ A := Nat.le_add_right _ _
    _ ≤ A * (n + 1)^4 := Nat.le_mul_of_pos_right _ hn
    _ ≤ p := hp
  have hp2 : 2 ≤ p := (by decide : 2 ≤ 2^64).trans hlarge
  let L := Nat.log 2 p + 1
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hlog : p ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have hL6 : L^6 ≤ p :=
    (sixth_power_le_two_pow _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge)).trans
      (Nat.pow_log_le_self _ (by omega))
  let d := C * (n + 1) * L
  have hB : B * (n + 1)^4 < p :=
    (Nat.mul_lt_mul_of_pos_right (show B < A from Nat.lt_add_of_pos_left (by decide)) hn).trans_le hp
  have hsq : (4 * L * d^2)^2 < p^2 := calc
    (4 * L * d^2)^2 = (B * (n + 1)^4) * L^6 := by dsimp [d, B]; ring
    _ ≤ (B * (n + 1)^4) * p := Nat.mul_le_mul_left _ hL6
    _ < p^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hB (by omega)
  have hm : 4 * L * d^2 < p := by
    by_contra hnlt
    exact (not_lt_of_ge (Nat.pow_le_pow_left (le_of_not_gt hnlt) 2)) hsq
  have hd : d^2 ≤ p := calc
    d^2 ≤ 4 * L * d^2 := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ p := hm.le
  have hfit : DG285.strictCap p d := by
    change p ^ (4 * d^2) < 2^p
    refine (Nat.pow_le_pow_left hlog _).trans_lt ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by rwa [← Nat.mul_assoc, Nat.mul_comm L 4])
  obtain ⟨hcap, hmax⟩ := maximal hp2
  have hsmall := small hp2 hcap
  have hlinear := Nat.le_self_pow (by decide : 2 ≠ 0) (johnson p)
  exact ⟨L, hL, hlog, hd, hmax d hfit, by omega⟩

theorem johnson_room : ∃ A : ℕ, ∀ n p : ℕ, A * (n + 1)^4 ≤ p → ∃ L : ℕ,
    1 ≤ L ∧ p ≤ 2^L ∧ (1000000 * (n + 1) * L)^2 ≤ p ∧
      1000000 * (n + 1) * L ≤ johnson p ∧ johnson p ≤ p / 3 :=
  johnson_room_for 1000000

#print axioms johnson_room_for
#print axioms johnson_room

end Andreev.Routing
