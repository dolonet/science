import PointedOrders

namespace Andreev.Cuts

variable {V : Type} [Fintype V]

private theorem later_position (e f : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V)) (earlier : ∀ j, j < i → e j = f j)
    (ne : e i ≠ f i) : i < e.symm (f i) := by
  apply lt_of_not_ge
  intro le
  rcases lt_or_eq_of_le le with before | equal
  · have same : f (e.symm (f i)) = f i :=
      (earlier _ before).symm.trans (e.apply_symm_apply _)
    exact ne ((congrArg e (f.injective same).symm).trans (e.apply_symm_apply _))
  · exact ne ((congrArg e equal.symm).trans (e.apply_symm_apply _))

theorem first_divergence (e f : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V)) (earlier : ∀ j, j < i → e j = f j)
    (ne : e i ≠ f i) : e.symm (e i) < e.symm (f i) ∧ f.symm (f i) < f.symm (e i) := by
  simpa only [Equiv.symm_apply_apply] using
    And.intro (later_position e f i earlier ne)
      (later_position f e i (fun j hj => (earlier j hj).symm) (Ne.symm ne))

theorem unique_order (S : Finset V) (e f : Fin (Fintype.card V) ≃ V)
    (same : ∀ x y : S, e.symm x.val < e.symm y.val ↔ f.symm x.val < f.symm y.val)
    (choices : ∀ i, (∀ j, j < i → e j = f j) → e i ≠ f i → e i ∈ S ∧ f i ∈ S) :
    e = f := by
  apply Equiv.ext
  intro i
  have wf : WellFounded ((· < ·) : Fin (Fintype.card V) → Fin (Fintype.card V) → Prop) :=
    wellFounded_lt
  refine wf.induction (C := fun j => e j = f j) i ?_
  intro j earlier
  by_contra ne
  obtain ⟨he, hf⟩ := choices j earlier ne
  obtain ⟨forward, backward⟩ := first_divergence e f j earlier ne
  exact (not_lt_of_ge backward.le) ((same ⟨e j, he⟩ ⟨f j, hf⟩).mp forward)

end Andreev.Cuts

#print axioms Andreev.Cuts.first_divergence
#print axioms Andreev.Cuts.unique_order
