import MarkedScan
import Mathlib.Data.Fintype.BigOperators

namespace Andreev.Marked

open scoped BigOperators

theorem layers {I A : Type} [Fintype I] [Fintype A] (tag : I → A) (B : ℕ)
    (bound : ∀ i : I, ∀ (T : Type) [Fintype T] (f : T → I),
      Function.Injective f → (∀ t, tag (f t) = tag i) → Fintype.card T ≤ B) :
    Fintype.card I ≤ Fintype.card A * B := by
  classical
  have fiber_bound (a : A) : Fintype.card {i // tag i = a} ≤ B := by
    by_cases nonempty : Nonempty {i // tag i = a}
    · obtain ⟨i⟩ := nonempty
      exact bound i.val {j // tag j = a} Subtype.val Subtype.val_injective
        (fun j => j.property.trans i.property.symm)
    · letI : IsEmpty {i // tag i = a} := ⟨fun i => nonempty ⟨i⟩⟩
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _
  calc
    Fintype.card I = ∑ a : A, Fintype.card {i // tag i = a} := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv tag)).symm
    _ ≤ ∑ _a : A, B := Finset.sum_le_sum fun a _ => fiber_bound a
    _ = Fintype.card A * B := by simp

end Andreev.Marked

#print axioms Andreev.Marked.layers
