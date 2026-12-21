import Mathlib.Algebra.Order.Ring.Nat

namespace Andreev.Bit

/-- Iterate a capped product, carrying only the capped accumulator. -/
def matrixBudgetLoop (cap factor : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => matrixBudgetLoop cap factor k (min (acc * factor) cap)

/-- Compare the square of the field size against the input-length budget.
The loop uses one multiplication and one minimum per successor of its fuel.
The initial minima use the original header operands. -/
def matrixBudget (p h n : ℕ) : ℕ :=
  let cap := n + 1
  let factor := min p cap
  let acc := matrixBudgetLoop cap factor (min h cap) 1
  min (acc * acc) cap

private theorem matrixBudget_min_mul (cap a b : ℕ) :
    min cap (a * b) = min cap (min cap a * min cap b) := by
  by_cases hc : cap = 0
  · simp [hc]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hca : cap ≤ a
  · have hfull := hca.trans (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb))
    have hcap := Nat.le_mul_of_pos_right cap
      (lt_min (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hb))
    rw [min_eq_left hfull, min_eq_left hca, min_eq_left hcap]
  · have hac := Nat.le_of_lt (Nat.lt_of_not_ge hca)
    by_cases hcb : cap ≤ b
    · have hfull := hcb.trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha))
      have hcap := Nat.le_mul_of_pos_left cap (Nat.pos_of_ne_zero ha)
      rw [min_eq_left hfull, min_eq_right hac, min_eq_left hcb, min_eq_left hcap]
    · rw [min_eq_right hac, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hcb))]

private theorem matrixBudgetLoop_eq (cap p k x : ℕ) :
    matrixBudgetLoop cap (min p cap) k (min cap x) = min cap (x * p ^ k) := by
  induction k generalizing x with
  | zero => simp [matrixBudgetLoop]
  | succ k ih =>
      have hstep : min (min cap x * min p cap) cap = min cap (x * p) := by
        rw [min_comm (min cap x * min p cap) cap, min_comm p cap, ← matrixBudget_min_mul]
      rw [matrixBudgetLoop, hstep, ih]
      rw [pow_succ', ← mul_assoc]

private theorem matrixBudget_capped_pow {p : ℕ} (hp : 2 ≤ p) (h cap : ℕ) :
    min cap (p ^ min h cap) = min cap (p ^ h) := by
  by_cases hh : h ≤ cap
  · rw [min_eq_left hh]
  · have hc : cap ≤ h := (Nat.lt_of_not_ge hh).le
    rw [min_eq_right hc]
    have hcap : cap ≤ p ^ cap := (Nat.lt_pow_self hp cap).le
    have hfull : cap ≤ p ^ h :=
      Nat.le_trans hcap (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) hc)
    rw [min_eq_left hcap, min_eq_left hfull]

theorem matrix_budget_eq {p : ℕ} (hp : 2 ≤ p) (h n : ℕ) :
    matrixBudget p h n = min (n + 1) ((p ^ h) ^ 2) := by
  have hone : min (n + 1) (1 : ℕ) = 1 := min_eq_right (Nat.succ_le_succ (Nat.zero_le n))
  have hacc : matrixBudgetLoop (n + 1) (min p (n + 1)) (min h (n + 1)) 1 =
      min (n + 1) (p ^ h) := by
    calc
      _ = min (n + 1) (1 * p ^ min h (n + 1)) := by
        simpa only [hone] using matrixBudgetLoop_eq (n + 1) p (min h (n + 1)) 1
      _ = _ := by rw [one_mul, matrixBudget_capped_pow hp]
  unfold matrixBudget
  dsimp only
  rw [hacc, min_comm _ (n + 1), ← matrixBudget_min_mul, pow_two]

/-- The state after a prefix is the initial state for the remaining fuel. -/
theorem matrix_budget_loop_split (cap factor k l acc : ℕ) :
    matrixBudgetLoop cap factor (k + l) acc =
      matrixBudgetLoop cap factor l (matrixBudgetLoop cap factor k acc) := by
  induction k generalizing acc with
  | zero => rw [Nat.zero_add, matrixBudgetLoop]
  | succ k ih => rw [Nat.succ_add, matrixBudgetLoop, matrixBudgetLoop, ih]

/-- Every loop prefix has a capped accumulator. -/
theorem matrix_budget_loop_le (cap factor k acc : ℕ) (ha : acc ≤ cap) :
    matrixBudgetLoop cap factor k acc ≤ cap := by
  induction k generalizing acc with
  | zero => exact ha
  | succ _ ih => exact ih _ (min_le_right _ _)

/-- The product at any loop step is at most the square of the cap. -/
theorem matrix_budget_loop_product_le (cap factor k acc : ℕ)
    (hf : factor ≤ cap) (ha : acc ≤ cap) :
    matrixBudgetLoop cap factor k acc * factor ≤ cap ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul (matrix_budget_loop_le cap factor k acc ha) hf

/-- Bounds for the fuel, factor, accumulator at every prefix, and raw products.
The loop-product bound applies before each clamp. The square-product bound
applies before the final clamp. -/
theorem matrix_budget_operand_bounds (p h n : ℕ) :
    let cap := n + 1
    let factor := min p cap
    let fuel := min h cap
    let acc := matrixBudgetLoop cap factor fuel 1
    fuel ≤ cap ∧ factor ≤ cap ∧
      (∀ k, matrixBudgetLoop cap factor k 1 ≤ cap ∧
        matrixBudgetLoop cap factor k 1 * factor ≤ cap ^ 2) ∧
      acc * acc ≤ cap ^ 2 := by
  dsimp only
  have hone : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hacc := matrix_budget_loop_le (n + 1) (min p (n + 1)) (min h (n + 1)) 1 hone
  refine ⟨min_le_right _ _, min_le_right _ _, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact matrix_budget_loop_le _ _ k 1 hone
  · exact matrix_budget_loop_product_le _ _ k 1 (min_le_right _ _) hone
  · rw [pow_two]
    exact Nat.mul_le_mul hacc hacc

/-- If the cap fits in `bits` binary digits, every raw multiplication
result bounded by its square fits in `2 * bits` binary digits. -/
theorem matrix_budget_product_bits {cap x bits : ℕ} (hcap : cap < 2 ^ bits)
    (hx : x ≤ cap ^ 2) : x < 2 ^ (2 * bits) := by
  rw [Nat.mul_comm, pow_mul]
  exact hx.trans_lt (Nat.pow_lt_pow_left hcap (by decide))

/-- At the level of natural-number operations, the loop uses one product and
one minimum per unit of fuel, with one final product and clamp. There are two
initial minima and one addition to set up the cap. -/
theorem matrix_budget_operation_bounds (h n : ℕ) :
    min h (n + 1) + 1 ≤ n + 2 ∧ min h (n + 1) + 3 ≤ n + 4 := by
  have hf := min_le_right h (n + 1)
  exact ⟨Nat.add_le_add_right hf 1, Nat.add_le_add_right hf 3⟩

theorem matrix_budget_le (p h n : ℕ) : matrixBudget p h n ≤ n + 1 :=
  min_le_right _ _

theorem matrix_budget_zero {p : ℕ} (hp : 2 ≤ p) (h : ℕ) : matrixBudget p h 0 = 1 := by
  rw [matrix_budget_eq hp]
  apply min_eq_left
  exact Nat.one_le_pow 2 (p ^ h) (Nat.pow_pos (Nat.zero_lt_of_lt hp))

#print axioms matrix_budget_eq
#print axioms matrix_budget_loop_split
#print axioms matrix_budget_operand_bounds
#print axioms matrix_budget_product_bits
#print axioms matrix_budget_operation_bounds
#print axioms matrix_budget_le
#print axioms matrix_budget_zero

end Andreev.Bit
