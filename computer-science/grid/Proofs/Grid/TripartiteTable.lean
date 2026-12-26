import Grid.TripartiteExecutable

namespace Grid.Tripartite
open Finset
variable {n : ℕ}

def inputRow (m : ℕ) (r : Fin (2 ^ m)) : Complexity.Image m :=
  fun i => r.val.testBit i.val

theorem inputRow_injective (m : ℕ) : Function.Injective (inputRow m) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < m
  · exact congrFun h ⟨t, ht⟩
  · have hb := pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (le_of_not_gt ht)
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le hb),
      Nat.testBit_eq_false_of_lt (j.isLt.trans_le hb)]

theorem inputRow_bijective (m : ℕ) : Function.Bijective (inputRow m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨inputRow_injective m, by rw [Complexity.table_card, Fintype.card_fin]⟩

/-- The full truth table in binary row order, including all rejected rows. -/
def generatedTable (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    List Bool :=
  let g := generated part sets k
  (List.finRange (2 ^ g.1)).map fun r => g.2.1 (inputRow g.1 r)

theorem generatedTable_length (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    (generatedTable part sets k).length ≤ 256 * (max 1 n)^6 := by
  simp only [generatedTable, List.length_map, List.length_finRange]
  simpa only [Complexity.table_card] using generated_table_bound part sets k

theorem generated_budget_agrees (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    (generated part sets k).2.2 = (output part sets k).2.2 := by
  classical
  by_cases hs : UniverseCovered sets
  · have hb := (coversUniverse_correct sets).mpr hs
    unfold generated output
    rw [if_pos hb, if_pos hs]
    change k + countedHoles part sets = compactBudget part sets k
    rw [countedHoles_correct, compactBudget]
  · have hb := (coversUniverse_correct sets).not.mpr hs
    unfold generated output
    rw [if_neg hb, if_neg hs]

theorem generated_budget_bound (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    (generated part sets k).2.2 ≤ k + 256 * (max 1 n)^6 := by
  rw [generated_budget_agrees]
  exact output_budget_bound part sets k

theorem guarded_generated_table_bound (part : Fin n → Fin 3)
    (sets : Finset (Finset (Fin n))) (k : ℕ) :
    Fintype.card (Complexity.Image ((generated part sets k).1 + 2)) ≤
      1024 * (max 1 n)^6 := by
  have hb := generated_table_bound part sets k
  rw [Complexity.table_card] at hb ⊢
  rw [pow_add]
  norm_num
  have h := Nat.mul_le_mul_right 4 hb
  calc
    2 ^ (generated part sets k).1 * 4 ≤ (256 * (max 1 n) ^ 6) * 4 := h
    _ = _ := by ring

end Grid.Tripartite
