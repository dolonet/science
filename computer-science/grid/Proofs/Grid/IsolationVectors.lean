import Grid.IsolationShortest
import Grid.Boxes
import Mathlib.Order.PiLex

/-!
# Specialization of the isolation argument to integer lattices

The order is local. The vector addition and decidable equality used for
placements are exactly those used by the rectangular screen definitions.
-/

namespace Grid.Isolation
open Finset

noncomputable def lexOrder (d : ℕ) : LinearOrderedAddCommGroup (Fin d → ℤ) where
  __ := (inferInstance : AddCommGroup (Fin d → ℤ))
  __ := (inferInstance : LinearOrder (Lex (Fin d → ℤ)))
  decidableEq := (inferInstance : DecidableEq (Fin d → ℤ))
  compare := fun a b => @compareOfLessAndEq (Lex (Fin d → ℤ)) a b _ _ (inferInstance : DecidableEq (Fin d → ℤ))
  compare_eq_compareOfLessAndEq := fun _ _ => rfl
  add_le_add_left x y h z := by
    rcases h with e|⟨k,earlier,lt⟩
    · exact Or.inl (congrArg (fun u : Fin d → ℤ => z + u) e)
    · exact Or.inr ⟨k,fun j hj => congrArg (z j + ·) (earlier j hj),add_lt_add_left lt _⟩

variable {d : ℕ} {X A B T : Finset (Fin d → ℤ)} {u : Fin d → ℤ}

theorem integer_isolation (h : Valid X A B T) (hu : u ∈ T) :
    ∃ E ⊆ X, Matches A B u E ∧
      ∀ F, (∀ x, x ∉ shift (A ∪ B) u → (x ∈ F ↔ x ∈ E)) →
        ∀ v ∈ T, Matches A B v F → v = u := by
  letI := lexOrder d
  obtain ⟨E,w⟩ := isolation h hu
  exact ⟨E,w.fits,w.realizes,w.only⟩

end Grid.Isolation

