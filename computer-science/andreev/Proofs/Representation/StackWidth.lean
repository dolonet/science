import FrozenRun

open Turing Function

namespace Andreev.Unroll

theorem initList_entry (m : FinTM2) (xs : List (m.Γ m.k₀)) (k : m.K) (j : ℕ) :
    ((initList m xs).stk k).get? j =
      if h : k = m.k₀ then cast (congrArg (fun i => Option (m.Γ i)) h.symm) (xs.get? j)
      else none := by
  by_cases h : k = m.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

theorem haltList_singleton_entry_zero (m : FinTM2) (b : m.Γ m.k₁) :
    ((haltList m [b]).stk m.k₁).get? 0 = some b := by
  simp [haltList]

private theorem initList_stack_length_le (m : FinTM2) (xs : List (m.Γ m.k₀)) (k : m.K) :
    ((initList m xs).stk k).length ≤ xs.length := by
  by_cases h : k = m.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

/-- Every stack through time `T` fits in the same interval of depths. -/
theorem iterate_frozen_initList_length (m : FinTM2) (xs : List (m.Γ m.k₀))
    (d : ℕ) (h : ∀ l, budget (m.m l) ≤ d) {t T : ℕ} (ht : t ≤ T) (k : m.K) :
    (((frozen m)^[t] (initList m xs)).stk k).length ≤ xs.length + d * T :=
  (iterate_frozen_length m d h (initList m xs) k t).trans
    (Nat.add_le_add (initList_stack_length_le m xs k) (Nat.mul_le_mul_left d ht))

/-- The last encoded depth is empty, so larger indices can be clamped to it. -/
theorem iterate_frozen_initList_entry_min (m : FinTM2) (xs : List (m.Γ m.k₀))
    (d : ℕ) (h : ∀ l, budget (m.m l) ≤ d) {t T : ℕ} (ht : t ≤ T) (k : m.K) (j : ℕ) :
    (((frozen m)^[t] (initList m xs)).stk k).get? (min j (xs.length + d * T)) =
      (((frozen m)^[t] (initList m xs)).stk k).get? j := by
  rcases le_total j (xs.length + d * T) with hj | hj
  · rw [min_eq_left hj]
  · have hl := iterate_frozen_initList_length m xs d h ht k
    rw [min_eq_right hj, List.get?_eq_none.mpr hl, List.get?_eq_none.mpr (hl.trans hj)]

#print axioms initList_entry
#print axioms haltList_singleton_entry_zero
#print axioms iterate_frozen_initList_length
#print axioms iterate_frozen_initList_entry_min

end Andreev.Unroll
