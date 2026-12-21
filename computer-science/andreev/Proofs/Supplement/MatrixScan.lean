import HeaderBound
import LengthScan

namespace Andreev.Bit

open Turing

/-- The arithmetic preparation uses a unary counter of length at most
one more than the number of supplied cells, even on a short input. -/
def scanInput (p h : ℕ) (xs : List Bool) : List Bool :=
  List.replicate (matrixBudget p h xs.length) true ++ [false] ++ xs

theorem scan_input_bound (p h : ℕ) (xs : List Bool) :
    (scanInput p h xs).length ≤ 2 * xs.length + 2 := by
  simp only [scanInput, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  have := matrix_budget_le p h xs.length
  omega

/-- Machine time starts after preparation of the counter. -/
def matrix_scan {p : ℕ} (hp : 2 ≤ p) (h : ℕ) (xs : List Bool) :
    TM2OutputsInTime lengthScan (scanInput p h xs)
      (some [decide (xs.length = (p^h)^2)]) (2 * xs.length + 4) := by
  have he : xs.length = matrixBudget p h xs.length ↔ xs.length = (p^h)^2 := by
    rw [matrix_budget_eq hp]
    omega
  have hx : decide (xs.length = (p^h)^2) = decide (xs.length = matrixBudget p h xs.length) :=
    by simp only [he]
  rw [hx]
  have ht := lengthScan_outputs (matrixBudget p h xs.length) xs
  refine ⟨ht.toEvalsTo, ht.steps_le_m.trans ?_⟩
  have := matrix_budget_le p h xs.length
  omega

#print axioms scan_input_bound
#print axioms matrix_scan

end Andreev.Bit
