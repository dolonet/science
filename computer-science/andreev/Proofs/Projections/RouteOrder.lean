import TourCard

namespace Andreev.Direct

open Andreev.Cuts

variable {M : ℕ}

def begins (root : Fin M) (v : Fin M → Fin M) : Prop :=
  ∀ i : Fin M, i.val = 0 → v i = root

noncomputable def visitOrder {root : Fin M} (t : Tours root) : Fin M ≃ Fin M :=
  (finCongr (Fintype.card_fin M).symm).trans (journey t root).val

theorem visit_at {root : Fin M} (t : Tours root) (i : Fin M) :
    visitOrder t i = (t.val : Fin M → Fin M)^[i.val] root :=
  journey_at t root (Fin.cast (Fintype.card_fin M).symm i)

theorem visit_begins {root : Fin M} (t : Tours root) : begins root (visitOrder t) := by
  intro i hi
  rw [visit_at,hi]
  rfl

#print axioms visit_at
#print axioms visit_begins

end Andreev.Direct
