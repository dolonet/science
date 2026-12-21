import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace Andreev.Lines

private def gridScale (p cutoff : ℕ) : ℕ := 32 * (p + cutoff + 2)

private def gridLog (s : ℕ) : ℕ := Nat.log 2 (s + 2) + 1

private def gridThreshold (p cutoff s : ℕ) : ℕ :=
  gridScale p cutoff * s * (Nat.sqrt (gridLog s) + 1)

/-- The exponent of the least power of `p` strictly above the grid threshold. -/
def gridJohnsonExponent (p cutoff s : ℕ) : ℕ :=
  Nat.log p (gridThreshold p cutoff s) + 1

def gridJohnsonPower (p cutoff s : ℕ) : ℕ := p ^ gridJohnsonExponent p cutoff s

def gridJohnsonConstant (p cutoff : ℕ) : ℕ := 64 * (p * gridScale p cutoff) ^ 4

theorem gridJohnsonExponent_pos (p cutoff s : ℕ) :
    0 < gridJohnsonExponent p cutoff s := Nat.succ_pos _

private theorem gridJohnson_nat_bounds {p s : ℕ} (hp : 1 < p) (hs : 2 ≤ s)
    (cutoff : ℕ) :
    cutoff < gridJohnsonPower p cutoff s ∧
    8 * (s - 1) < gridJohnsonPower p cutoff s ∧
    16 * (s - 1)^2 * (Nat.log 2 (gridJohnsonPower p cutoff s) + 1) <
      gridJohnsonPower p cutoff s ^ 2 ∧
    gridJohnsonPower p cutoff s ^ 4 ≤
      16 * (p * gridScale p cutoff)^4 * s^4 * gridLog s ^ 2 := by
  let A := gridScale p cutoff
  let n := gridLog s
  let r := Nat.sqrt n + 1
  let T := gridThreshold p cutoff s
  let P := gridJohnsonPower p cutoff s
  have hn : 1 ≤ n := Nat.succ_pos _
  have hr : 1 ≤ r := Nat.succ_pos _
  have hA : 32 ≤ A := by dsimp [A, gridScale]; omega
  have hpA : p + 2 ≤ A := by dsimp [A, gridScale]; omega
  have hcutA : cutoff < A := by dsimp [A, gridScale]; omega
  have hT : T = A * s * r := rfl
  have hTpos : 0 < T := by rw [hT]; positivity
  have hTP : T < P := Nat.lt_pow_succ_log_self hp T
  have hPpos : 0 < P := (Nat.zero_le T).trans_lt hTP
  have hPT : P ≤ p * T := by
    change p ^ (Nat.log p T + 1) ≤ p * T
    rw [pow_succ, Nat.mul_comm p T]
    exact Nat.mul_le_mul_right p (Nat.pow_log_le_self p hTpos.ne')
  have hAs : A * s ≤ T := by
    rw [hT]
    simpa using Nat.mul_le_mul_left (A * s) hr
  have hAP : A < P := by
    have h : A ≤ A * s := by
      simpa using Nat.mul_le_mul_left A (show 1 ≤ s by omega)
    exact (h.trans hAs).trans_lt hTP
  have hwide : 8 * (s - 1) < P := calc
    8 * (s - 1) ≤ A * s := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    _ ≤ T := hAs
    _ < P := hTP
  have hsExp : s < 2 ^ n :=
    (Nat.lt_add_of_pos_right (show 0 < 2 by decide)).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s + 2))
  have hrExp : r ≤ 2 ^ n :=
    (Nat.succ_le_succ (Nat.sqrt_le_self n)).trans (Nat.lt_two_pow n)
  -- Bound the logarithm of the selected power by a constant times n.
  have hExp : P < 2 ^ (p + A + 2 * n) := calc
    P ≤ p * T := hPT
    _ = p * A * s * r := by rw [hT]; ac_rfl
    _ < 2 ^ p * 2 ^ A * 2 ^ n * 2 ^ n := by
      apply Nat.mul_lt_mul_of_lt_of_le _ hrExp (by omega)
      apply Nat.mul_lt_mul_of_le_of_lt _ hsExp (by positivity)
      exact Nat.mul_le_mul (Nat.lt_two_pow p).le (Nat.lt_two_pow A).le
    _ = _ := by simp only [two_mul, pow_add, mul_assoc]
  have hlog : Nat.log 2 P + 1 ≤ (p + A + 2) * n := calc
    Nat.log 2 P + 1 ≤ p + A + 2 * n :=
      (Nat.lt_pow_iff_log_lt (by decide) hPpos.ne').mp hExp
    _ ≤ (p + A + 2) * n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right
        (by simpa using Nat.mul_le_mul_left (p + A) hn) _
  have hscale : 16 * (p + A + 2) ≤ A^2 := calc
    16 * (p + A + 2) ≤ 16 * (2 * A) := Nat.mul_le_mul_left _ (by omega)
    _ = 32 * A := by ring
    _ ≤ A^2 := by rw [pow_two]; exact Nat.mul_le_mul_right A hA
  have hnlt : n < r^2 := Nat.lt_succ_sqrt' n
  have hlower : 16 * (s - 1)^2 * (Nat.log 2 P + 1) < P^2 := calc
    16 * (s - 1)^2 * (Nat.log 2 P + 1) ≤
        16 * s^2 * ((p + A + 2) * n) := by
      gcongr
      exact Nat.sub_le _ _
    _ = (16 * (p + A + 2)) * s^2 * n := by ring
    _ ≤ A^2 * s^2 * n := by gcongr
    _ ≤ T^2 := by
      rw [hT, mul_pow, mul_pow]
      exact Nat.mul_le_mul_left _ hnlt.le
    _ < P^2 := Nat.pow_lt_pow_left hTP (by decide)
  have hroot : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
  have hr2 : r^2 ≤ 4 * n := calc
    r^2 ≤ (2 * Nat.sqrt n)^2 := Nat.pow_le_pow_left (by dsimp [r]; omega) 2
    _ = 4 * Nat.sqrt n ^ 2 := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
  have hupper : P^4 ≤ 16 * (p * A)^4 * s^4 * n^2 := calc
    P^4 ≤ (p * T)^4 := Nat.pow_le_pow_left hPT 4
    _ = (p * A)^4 * s^4 * (r^2)^2 := by rw [hT]; ring
    _ ≤ (p * A)^4 * s^4 * (4 * n)^2 := by gcongr
    _ = _ := by ring
  exact ⟨hcutA.trans hAP, hwide, hlower, hupper⟩

private theorem log_le_round_up {x : ℕ} (hx : 0 < x) :
    Real.logb 2 (x : ℝ) ≤ ((Nat.log 2 x + 1 : ℕ) : ℝ) := by
  have h : (x : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 x + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by exact_mod_cast hx) h
  simpa [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

private theorem gridLog_le_real (s : ℕ) :
    (gridLog s : ℝ) ≤ 2 * Real.logb 2 ((s + 2 : ℕ) : ℝ) := by
  let x := s + 2
  have hx : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 2 ≤ x by dsimp [x]; omega)
  have hpow : (2 : ℝ)^Nat.log 2 x ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 by dsimp [x]; omega)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  have hone := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx
  rw [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hone
  change ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (x : ℝ)
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hlog, hone]

/-- A computable characteristic-locked scale, with a fixed lower cutoff. -/
theorem gridJohnsonPower_bounds {p s : ℕ} (hp : 1 < p) (hs : 2 ≤ s) (cutoff : ℕ) :
    cutoff < gridJohnsonPower p cutoff s ∧
    8 * (s - 1) < gridJohnsonPower p cutoff s ∧
    4 * ((s - 1 : ℕ) : ℝ) * Real.sqrt (Real.logb 2 (gridJohnsonPower p cutoff s)) <
      (gridJohnsonPower p cutoff s : ℝ) ∧
    ((gridJohnsonPower p cutoff s ^ 4 : ℕ) : ℝ) ≤
      (gridJohnsonConstant p cutoff : ℝ) * (s : ℝ)^4 *
        (Real.logb 2 ((s + 2 : ℕ) : ℝ))^2 := by
  obtain ⟨hcut, hwide, hlower, hupper⟩ := gridJohnson_nat_bounds hp hs cutoff
  let P := gridJohnsonPower p cutoff s
  have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.zero_le cutoff).trans_lt hcut
  have hlog := log_le_round_up ((Nat.zero_le cutoff).trans_lt hcut)
  have hPone : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P from (Nat.zero_le cutoff).trans_lt hcut)
  have hlognonneg : 0 ≤ Real.logb 2 (P : ℝ) := Real.logb_nonneg (by norm_num) hPone
  have hsq :
      (4 * ((s - 1 : ℕ) : ℝ) * Real.sqrt (Real.logb 2 (P : ℝ)))^2 < (P : ℝ)^2 := calc
    _ = 16 * ((s - 1 : ℕ) : ℝ)^2 * Real.logb 2 (P : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlognonneg]
      norm_num
    _ ≤ 16 * ((s - 1 : ℕ) : ℝ)^2 * ((Nat.log 2 P + 1 : ℕ) : ℝ) := by gcongr
    _ < _ := by exact_mod_cast hlower
  refine ⟨hcut, hwide, lt_of_pow_lt_pow_left 2 hP.le hsq, ?_⟩
  calc
    _ ≤ 16 * ((p * gridScale p cutoff : ℕ) : ℝ)^4 * (s : ℝ)^4 * (gridLog s : ℝ)^2 := by
      exact_mod_cast hupper
    _ ≤ 16 * ((p * gridScale p cutoff : ℕ) : ℝ)^4 * (s : ℝ)^4 *
        (2 * Real.logb 2 ((s + 2 : ℕ) : ℝ))^2 := by
      gcongr
      exact gridLog_le_real s
    _ = _ := by
      unfold gridJohnsonConstant
      push_cast
      ring

/-- In a fixed characteristic, the fourth power has order at most `s^4 log²(s+2)`. -/
theorem exists_grid_johnson_power {p : ℕ} (hp : Nat.Prime p) (cutoff : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ, 2 ≤ s →
      ∃ a : ℕ, 0 < a ∧
        let P := p ^ a
        cutoff < P ∧ 8 * (s - 1) < P ∧
          4 * ((s - 1 : ℕ) : ℝ) * Real.sqrt (Real.logb 2 (P : ℝ)) < (P : ℝ) ∧
          ((P ^ 4 : ℕ) : ℝ) ≤ (C : ℝ) * (s : ℝ)^4 *
            (Real.logb 2 ((s + 2 : ℕ) : ℝ))^2 := by
  refine ⟨gridJohnsonConstant p cutoff, ?_, ?_⟩
  · have : 0 < p := hp.pos
    unfold gridJohnsonConstant gridScale
    positivity
  · intro s hs
    exact ⟨gridJohnsonExponent p cutoff s, gridJohnsonExponent_pos p cutoff s,
      gridJohnsonPower_bounds hp.one_lt hs cutoff⟩

end Andreev.Lines

#print axioms Andreev.Lines.gridJohnsonExponent_pos
#print axioms Andreev.Lines.gridJohnsonPower_bounds
#print axioms Andreev.Lines.exists_grid_johnson_power
