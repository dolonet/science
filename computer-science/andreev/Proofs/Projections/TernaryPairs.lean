import Andreev.Projection
import Mathlib.Data.Fintype.BigOperators

namespace Andreev.Cuts

/-- A nested pair assigns each index to one of three membership classes. -/
theorem ternary_pairs (v a b : ℕ) :
    Fintype.card {p : Finset (Fin v) × Finset (Fin v) //
      p.1 ⊆ p.2 ∧ p.1.card = a ∧ p.2.card = b} ≤ 3^v := by
  let code (p : Finset (Fin v) × Finset (Fin v)) (i : Fin v) : Fin 3 :=
    if i ∈ p.1 then 0 else if i ∈ p.2 then 1 else 2
  have first (p : Finset (Fin v) × Finset (Fin v)) (i : Fin v) :
      i ∈ p.1 ↔ code p i = 0 := by
    by_cases h₁ : i ∈ p.1
    · simp [code, h₁]
    · by_cases h₂ : i ∈ p.2 <;> simp [code, h₁, h₂]
  have second (p : Finset (Fin v) × Finset (Fin v)) (h : p.1 ⊆ p.2) (i : Fin v) :
      i ∈ p.2 ↔ code p i ≠ 2 := by
    by_cases h₁ : i ∈ p.1
    · simp [code, h₁, h h₁]
    · by_cases h₂ : i ∈ p.2 <;> simp [code, h₁, h₂]
  calc
    _ ≤ Fintype.card (Fin v → Fin 3) := by
      apply Fintype.card_le_of_injective (fun p => code p.val)
      intro p q eq
      change code p.val = code q.val at eq
      apply Subtype.ext
      apply Prod.ext
      · ext i
        rw [first p.val i, first q.val i, congrFun eq i]
      · ext i
        rw [second p.val p.property.1 i, second q.val q.property.1 i, congrFun eq i]
    _ = 3^v := by simp [Fintype.card_fun]

end Andreev.Cuts

#print axioms Andreev.Cuts.ternary_pairs
