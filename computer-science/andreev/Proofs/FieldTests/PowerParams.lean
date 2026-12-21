import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Andreev.PowerTest

private theorem constraint_count_lt {m b c d : ℕ}
    (hm : 0 < m) (hwidth : m / 2 + c < m) (hd : 2 ≤ d) (hb : c * b = d * (m * m)) :
    m * (b + m / 2 + c) + d * m.choose 2 < (m + c) * b := by
  have hchoose : m.choose 2 * 2 ≤ m * m := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self (m * (m - 1)) 2).trans
      (Nat.mul_le_mul_left m (by omega))
  have hbudget : m * m + d * m.choose 2 ≤ d * (m * m) := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 by decide)
    calc
      (m * m + d * m.choose 2) * 2 = 2 * (m * m) + d * (m.choose 2 * 2) := by ring
      _ ≤ d * (m * m) + d * (m * m) :=
        add_le_add (Nat.mul_le_mul_right (m * m) hd) (Nat.mul_le_mul_left d hchoose)
      _ = d * (m * m) * 2 := by ring
  calc
    m * (b + m / 2 + c) + d * m.choose 2 =
        m * b + (m * (m / 2 + c) + d * m.choose 2) := by ring
    _ < m * b + (m * m + d * m.choose 2) :=
      Nat.add_lt_add_left (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hwidth hm) _) _
    _ ≤ m * b + d * (m * m) := Nat.add_le_add_left hbudget _
    _ = (m + c) * b := by rw [← hb, add_mul]

/-- Numerical parameter choice for the auxiliary polynomial in Lemma 8.
Round the lower endpoint up to an even order and use the manuscript's
X-degree cap, b = r * m^2. -/
theorem exists_power_test_parameters {Q r c d S : ℕ}
    (hr : 2 ≤ r) (hc : 0 < c) (hd : d = r * c)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt Q)
    (hS : (Q : ℝ) / 2 + 2 * d * Real.sqrt Q ≤ S) :
    ∃ m b : ℕ, 0 < b ∧ 2 ≤ m ∧ m % 2 = 0 ∧ m ≤ Q ∧
      m * (b + m / 2 + c) + d * m.choose 2 < (m + c) * b ∧
      r * b + d < Q ∧ m / 2 + c ≤ S ∧ (m / 2 + c) * Q ≤ m * S := by
  subst d
  set x := Real.sqrt (Q : ℝ)
  have hxSq : x ^ 2 = (Q : ℝ) := Real.sq_sqrt (by positivity)
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hrPos : (0 : ℝ) < r := by linarith only [hrR]
  have hrLe : (r : ℝ) ≤ (r : ℝ) * c := by
    simpa using mul_le_mul_of_nonneg_left hcR hrPos.le
  push_cast at hsmall hS
  have hrSmall : (100 : ℝ) * r ≤ x := by linarith only [hrLe, hsmall]
  have hxOne : (1 : ℝ) ≤ x := by linarith only [hrR, hrSmall]
  have hxPos : 0 < x := by linarith only [hxOne]
  have hxLeQ : x ≤ (Q : ℝ) := by
    nlinarith only [hxSq, mul_le_mul_of_nonneg_left hxOne hxPos.le]
  have hQPos : (0 : ℝ) < Q := hxPos.trans_le hxLeQ

  let k : ℕ := ⌈x / (4 * (r : ℝ))⌉₊
  let m : ℕ := 2 * k
  let b : ℕ := r * m ^ 2
  have hk : 1 ≤ k := Nat.one_le_ceil_iff.mpr (div_pos hxPos (by positivity))
  have hm : 2 ≤ m := by
    change 2 ≤ 2 * k
    omega
  have hmPos : 0 < m := by omega
  have hmEven : m % 2 = 0 := by
    change (2 * k) % 2 = 0
    omega
  have hmHalf : m / 2 = k := by
    change (2 * k) / 2 = k
    omega
  have hb : 0 < b := Nat.mul_pos (by omega) (pow_pos hmPos _)

  -- The ceiling increases r*m by less than 2*r.
  have hdivPos : 0 < 4 * (r : ℝ) := by positivity
  have hRoundLo : x / (4 * (r : ℝ)) ≤ k := Nat.le_ceil _
  have hRoundHi : (k : ℝ) < x / (4 * (r : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hxPos.le hdivPos.le)
  have hLower : x / 2 ≤ (r : ℝ) * m := by
    have h := (div_le_iff hdivPos).mp hRoundLo
    change x / 2 ≤ (r : ℝ) * ((2 * k : ℕ) : ℝ)
    push_cast
    linarith only [h]
  have hUpper : (r : ℝ) * m ≤ 2 * x / 3 := by
    have h := (lt_div_iff hdivPos).mp (show (k : ℝ) - 1 < x / (4 * r) by
      linarith only [hRoundHi])
    change (r : ℝ) * ((2 * k : ℕ) : ℝ) ≤ 2 * x / 3
    push_cast
    linarith only [h, hrSmall]

  have hcMReal : (50 : ℝ) * c ≤ m := by
    refine le_of_mul_le_mul_left ?_ hrPos
    linarith only [hsmall, hLower]
  have hcM : 50 * c ≤ m := by exact_mod_cast hcMReal
  have hwidth : m / 2 + c < m := by omega
  have hmQReal : (m : ℝ) < (Q : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hrR (show (0 : ℝ) ≤ m by positivity)
    linarith only [h, hUpper, hxLeQ, hQPos]
  have hmQ : m ≤ Q := by
    have : (m : ℝ) ≤ (Q : ℝ) := by linarith only [hmQReal, hQPos]
    exact_mod_cast this

  have hcostSq : ((r : ℝ) * m) ^ 2 ≤ (2 * x / 3) ^ 2 :=
    pow_le_pow_left (by positivity) hUpper 2
  have hcostReal : (r : ℝ) * b + (r : ℝ) * c < Q := by
    change (r : ℝ) * ((r * m ^ 2 : ℕ) : ℝ) + (r : ℝ) * c < Q
    push_cast
    nlinarith only [hcostSq, hsmall, hxLeQ, hxSq, hQPos]
  have hcost : r * b + r * c < Q := by exact_mod_cast hcostReal

  -- Multiplying the lower endpoint by 2*c*x gives the remaining
  -- contribution c*Q to the degree bound.
  have hExtra : (c : ℝ) * Q ≤ 2 * ((r : ℝ) * c) * x * m := calc
    (c : ℝ) * Q = (2 * c * x) * (x / 2) := by rw [← hxSq]; ring
    _ ≤ (2 * c * x) * ((r : ℝ) * m) := mul_le_mul_of_nonneg_left hLower (by positivity)
    _ = 2 * ((r : ℝ) * c) * x * m := by ring
  have hMassReal : ((k : ℝ) + c) * Q ≤ (m : ℝ) * S := by
    have hmR : (m : ℝ) = 2 * (k : ℝ) := by simp [m]
    have h := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ m by positivity)
    nlinarith only [h, hExtra, congrArg (fun z : ℝ => z * Q) hmR]
  have hMass : (m / 2 + c) * Q ≤ m * S := by
    rw [hmHalf]
    exact_mod_cast hMassReal
  have hRows : m / 2 + c ≤ S := by
    refine Nat.le_of_mul_le_mul_right (hMass.trans ?_) (by omega)
    exact (Nat.mul_le_mul_right S hmQ).trans_eq (Nat.mul_comm Q S)

  have hdGe : 2 ≤ r * c := by
    simpa using mul_le_mul hr (show 1 ≤ c by omega) (by decide : 0 ≤ (1 : ℕ))
      (show 0 ≤ r by omega)
  refine ⟨m, b, hb, hm, hmEven, hmQ, ?_, hcost, hRows, hMass⟩
  apply constraint_count_lt hmPos hwidth hdGe
  dsimp [b]
  ring

end Andreev.PowerTest

#print axioms Andreev.PowerTest.exists_power_test_parameters
