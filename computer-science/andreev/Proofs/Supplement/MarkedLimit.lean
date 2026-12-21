import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Andreev.Marked

private theorem thousand_mul_lt_pow (n : ℕ) :
    1000 * n < 2 ^ (Nat.log 2 n + 11) := by
  calc
    1000 * n ≤ 2 ^ 10 * n := by omega
    _ < 2 ^ 10 * 2 ^ (Nat.log 2 n + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) n) (by decide)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem size_log_le (N n : ℕ) (hN : 0 < N) (hsize : N ≤ 1000 * n)
    (hlog : 128 ≤ Nat.log 2 n) :
    N * Nat.log 2 N ≤ 2000 * (n * Nat.log 2 n) := by
  have hlogN : Nat.log 2 N ≤ 2 * Nat.log 2 n := by
    have h := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hN)
      (hsize.trans_lt (thousand_mul_lt_pow n))
    omega
  calc
    _ ≤ (1000 * n) * (2 * Nat.log 2 n) := Nat.mul_le_mul hsize hlogN
    _ = _ := by ring

private theorem pow_le_add_factorial (k b : ℕ) : b ^ k ≤ (b + k).factorial := by
  induction k with
  | zero =>
    simpa using Nat.factorial_pos b
  | succ k ih =>
    rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
    calc
      b ^ k * b = b * b ^ k := Nat.mul_comm _ _
      _ ≤ (b + k + 1) * (b + k).factorial := Nat.mul_le_mul (by omega) ih

/-- The count of placement descriptions, times the bound on ordered cycles, is
strictly below the factorial lower bound on matchings. -/
theorem placement_count_lt_factorial (A r n : ℕ) (heven : n = 2 * r)
    (hlog : 128 ≤ Nat.log 2 n) (hsize : 128 * (36 * A + 3) ≤ n) :
    let l := Nat.log 2 n
    let Q := (1000 * n) ^ A
    let m := n * l / 512
    Q ^ 2 * (Q + 1) * 3 ^ (1 + 6 * m) * (n * 3 ^ n) < r.factorial := by
  let l := Nat.log 2 n
  let Q := (1000 * n) ^ A
  let m := n * l / 512
  change Q ^ 2 * (Q + 1) * 3 ^ (1 + 6 * m) * (n * 3 ^ n) < r.factorial
  let q := (l + 11) * A
  let E := 3 * q + l + 4 + 12 * m + 2 * n
  have hQ : Q ≤ 2 ^ q := by
    dsimp [Q, q, l]
    rw [pow_mul]
    exact Nat.pow_le_pow_left (thousand_mul_lt_pow n).le A
  have hQsucc : Q + 1 ≤ 2 ^ (q + 1) := by
    have hpos : 0 < 2 ^ q := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have hn : n ≤ 2 ^ (l + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hthree (j : ℕ) : 3 ^ j ≤ 2 ^ (2 * j) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have hupper : Q ^ 2 * (Q + 1) * 3 ^ (1 + 6 * m) * (n * 3 ^ n) ≤ 2 ^ E := by
    calc
      _ ≤ (2 ^ q) ^ 2 * 2 ^ (q + 1) * 2 ^ (2 * (1 + 6 * m)) *
          (2 ^ (l + 1) * 2 ^ (2 * n)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hQ 2) hQsucc) (hthree _))
          (Nat.mul_le_mul hn (hthree _))
      _ = 2 ^ E := by
        rw [← pow_mul]
        simp only [← pow_add]
        dsimp [E]
        congr 1
        omega
  have hpoly : 128 * (3 * q + l + 4) ≤ n * l := by
    have hl : 2 ≤ l := by omega
    have hsmall := Nat.mul_le_mul_left (33 * A + 2) hl
    have hcoeff : 3 * q + l + 4 ≤ (36 * A + 3) * l := by
      dsimp [q]
      nlinarith
    calc
      _ ≤ 128 * ((36 * A + 3) * l) := Nat.mul_le_mul_left _ hcoeff
      _ = (128 * (36 * A + 3)) * l := by ring
      _ ≤ n * l := Nat.mul_le_mul_right _ hsize
  have hm : 512 * m ≤ n * l := by
    dsimp [m]
    omega
  have hlinear : 128 * n ≤ n * l := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hlog
  have hbudget : 128 * E ≤ 6 * (n * l) := by
    dsimp [E]
    omega
  let k := n / 4
  have hk : 2 ^ (l - 2) ≤ k := by
    have hpow : 2 ^ l ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsplit : l - 2 + 2 = l := by omega
    rw [← hsplit, pow_add] at hpow
    dsimp [k]
    omega
  have htail : 8 * k ≥ n := by
    dsimp [k]
    omega
  have hhalf : l ≤ 2 * (l - 2) := by omega
  have hlower : n * l ≤ 16 * ((l - 2) * k) := by
    calc
      _ ≤ (8 * k) * (2 * (l - 2)) := Nat.mul_le_mul htail hhalf
      _ = _ := by ring
  have hpositive : 0 < n * l := Nat.mul_pos (by omega) (by omega)
  have hexp : E < (l - 2) * k := by omega
  calc
    _ ≤ 2 ^ E := hupper
    _ < 2 ^ ((l - 2) * k) := Nat.pow_lt_pow_right (by decide) hexp
    _ = (2 ^ (l - 2)) ^ k := pow_mul _ _ _
    _ ≤ k ^ k := Nat.pow_le_pow_left hk k
    _ ≤ (k + k).factorial := pow_le_add_factorial k k
    _ ≤ r.factorial := Nat.factorial_le (by dsimp [k]; omega)

end Andreev.Marked

#print axioms Andreev.Marked.size_log_le
#print axioms Andreev.Marked.placement_count_lt_factorial
