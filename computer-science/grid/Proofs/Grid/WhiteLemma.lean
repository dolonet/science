import Grid.WhiteDisjoint
import Grid.WhiteUnique

/-! Lemma 6, with the invariance condition expanded over the truth table. -/
namespace Grid.White
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G] {X B C T : Finset G}

theorem lemma6 (h : Valid X ∅ B T) (hi : Stable X B T) :
    Separated B T ∧ ∀ C, Valid X ∅ C T → Stable X C T → B = C :=
  ⟨separated h hi, fun _ k ki => unique h hi (separated h hi) k ki (separated k ki)⟩

theorem lattice {d : ℕ} {X B T : Finset (Fin d → ℤ)}
    (h : Valid X ∅ B T)
    (hi : ∀ E ∈ table X ∅ B T, ∀ z, shift E z ⊆ X → shift E z ∈ table X ∅ B T) :
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (shift B u) (shift B v)) ∧
    ∀ C, Valid X ∅ C T →
      (∀ E ∈ table X ∅ C T, ∀ z, shift E z ⊆ X → shift E z ∈ table X ∅ C T) → B = C := by
  letI := Isolation.lexOrder d
  exact lemma6 h hi

end Grid.White
