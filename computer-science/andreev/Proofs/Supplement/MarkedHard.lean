import MarkedCatalog
import MarkedClass
import MarkedLimit

namespace Andreev.Marked

/-- Some matching forces many addresses simultaneously over all allowed fields. -/
theorem hard_matching (A r : ℕ) (hr : 0 < r) (hlog : 128 ≤ Nat.log 2 (2*r))
    (hsize : 128*(36*A+3) ≤ 2*r) :
    ∃ σ : Equiv.Perm (Fin r), ∀ q : ℕ, 0 < q → q ≤ (1000*(2*r))^A →
      ¬ AtOrder (cycleGraph hr σ) q (2*r * Nat.log 2 (2*r) / 512) := by
  have cb : ClassBound (cycleGraph hr) (2*r * 3^(2*r)) := by
    intro τ T _ f hf he
    apply class_bound hr τ f hf
    intro x
    obtain ⟨b,e,h⟩ := he x
    exact ⟨⟨b,e,h⟩⟩
  by_contra! h
  have small := catalogue cb h
  rw [Fintype.card_perm, Fintype.card_fin] at small
  exact (placement_count_lt_factorial A r _ rfl hlog hsize).not_le small

#print axioms hard_matching

end Andreev.Marked
