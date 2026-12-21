import CostFamily
import JointProjection
import SourceSupport
import TargetSupport

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection DG29.NW MvPolynomial
open scoped Classical

variable {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B)

theorem joint_zero {L d w : ℕ} (room : L + d*w + 1 + L*(d+1) ≤ s) :
    ∃ a : Choice L d w ↪ {x // t.openPred x},
      ∀ j i, (a j).val (.inr i) = false := by
  have hn : L+d*w ≤ s := (Nat.le_succ _).trans ((Nat.le_add_right _ _).trans room)
  have pick : ∀ j : Choice L d w, ∃ u, t.pred u = padded hn (allowed j) := by
    intro j
    obtain ⟨c,hc⟩ := choice_circuit j
    obtain ⟨u,h⟩ := t.realizes c room hn
    rw [show allowed j = c.accepted from (funext fun x => propext (hc x)).symm]
    exact ⟨u,funext fun x => propext (h x)⟩
  choose u hu using pick
  have inject : Function.Injective u := by
    intro i j h
    apply allowed_injective
    apply padded_injective hn
    rw [← hu, ← hu, h]
  let a : Choice L d w → {x // t.openPred x} := fun j =>
    ⟨Sum.elim (u j) (fun _ => false), by
      change t.pred (u j) (fun _ => false)
      rw [hu]
      exact ⟨allowed_zero j,fun _ _ => rfl⟩⟩
  refine ⟨⟨a,?_⟩,fun _ _ => rfl⟩
  intro i j h
  exact inject (funext fun r => congrArg (fun x => x.val (.inl r)) h)

theorem joint_support (R : Type) [Field R] {L d w : ℕ}
    (room : L + d*w + 1 + L*(d+1) ≤ s) :
    w ^ (L*d) ≤ (t.jointPolynomial R).support.card := by
  obtain ⟨a,_⟩ := t.joint_zero room
  rw [← choice_card]
  exact target_support (R := R) t.openPred a

theorem projection_count {E R : Type} [Field E] [Fintype E] [Field R] {e L d w : ℕ}
    (room : L + d*w + 1 + L*(d+1) ≤ s)
    (h : IsProjection (nisanWigderson E R e) (t.jointPolynomial R)) :
    w ^ (L*d) ≤ Fintype.card E ^ (e+1) :=
  (t.joint_support R room).trans (source_support _ h)

#print axioms joint_zero
#print axioms joint_support
#print axioms projection_count

end Andreev.Cost.Catalogue
