import MarkedPorts
import MarkedMatching
import Mathlib.Data.Fintype.Perm

namespace Andreev.Marked

variable {r : ℕ} (hr : 0 < r) (τ : Equiv.Perm (Fin r))

/-- The images of the cycle determine the permutation, even for multiple bonds. -/
theorem class_bound {X : Type} [Fintype X] (σ : X → Equiv.Perm (Fin r))
    (inj : Function.Injective σ) (same : ∀ x, Nonempty (Renaming hr (σ x) τ)) :
    Fintype.card X ≤ 2*r * 3^(2*r) := by
  classical
  let f := fun x => Classical.choice (same x)
  let code := fun x => cycleCode (f x)
  have hc : Function.Injective code := by
    intro x y he
    obtain ⟨hn,hb⟩ := cycleCode_inj (f x) (f y) he
    exact inj (matching_inj (f x) (f y) hn hb)
  simpa only [Nodes, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective code hc

theorem class_size :
    Nat.card {σ : Equiv.Perm (Fin r) // Nonempty (Renaming hr σ τ)} ≤ 2*r * 3^(2*r) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact class_bound hr τ Subtype.val Subtype.val_injective Subtype.property

#print axioms class_bound
#print axioms class_size

end Andreev.Marked
