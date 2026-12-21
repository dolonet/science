import Reduction
import Andreev.Joint

/-! The joint projection of the D.1 table for an arbitrary partition of the
given circuit's inputs into switch inputs and data inputs. -/
namespace DG285.Plane
open Andreev.Projection
open scoped BigOperators Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    {s n k : ℕ} {Switch Data : Type*}
    (t : Tower F K) (c : Grid.Circuit n s) (h : Room F K s k)
    (e : (Switch ⊕ Data) ≃ Fin n)

private def reindex (a : Result K c k) :
    Representation K K (BoundedPolynomial K k) (Switch ⊕ Data) Bool where
  toTable := a.rep.toTable
  address := e.toEmbedding.trans a.rep.address
  read := a.rep.read ∘ e
  accepts x := Grid.accepted c (x ∘ e.symm)
  equiv := a.rep.equiv.trans (Equiv.subtypeEquiv
    (Equiv.arrowCongr e.symm (Equiv.refl Bool)) (by
      intro x
      change a.rep.accepts x ↔ Grid.accepted c ((x ∘ e) ∘ e.symm)
      rw [a.onBits]
      simp only [Function.comp_def, Equiv.apply_symm_apply]))
  read_eq p i := a.rep.read_eq p (e i)

private theorem reindex_weight (a : Result K c k) {S : Type*} [CommSemiring S]
    (weight : (Switch ⊕ Data) → Bool → S) (row col : K) :
    (reindex c e a).cellWeight weight row col =
      a.rep.cellWeight (weight ∘ e.symm) row col := by
  by_cases hm : a.rep.marked row col
  · by_cases hr : ∃ i, a.rep.address i = row
    · obtain ⟨i, rfl⟩ := hr
      have hi : (reindex c e a).address (e.symm i) = a.rep.address i := by
        change a.rep.address (e (e.symm i)) = a.rep.address i
        rw [Equiv.apply_symm_apply]
      have hm' : (reindex c e a).marked ((reindex c e a).address (e.symm i)) col := by
        rw [hi]
        exact hm
      rw [← hi, (reindex c e a).cellWeight_marked_address _ _ hm', hi,
        a.rep.cellWeight_marked_address _ _ hm]
      change weight (e.symm i) (a.rep.read (e (e.symm i)) col) =
        weight (e.symm i) (a.rep.read i col)
      rw [Equiv.apply_symm_apply]
    · have hr' : ¬ ∃ i, (reindex c e a).address i = row := by
        rintro ⟨i, hi⟩
        exact hr ⟨e i, hi⟩
      rw [(reindex c e a).cellWeight_marked_other weight hm hr',
        a.rep.cellWeight_marked_other _ hm hr]
  · rw [(reindex c e a).cellWeight_unmarked weight hm, a.rep.cellWeight_unmarked _ hm]

section Weighted

variable [Fintype Switch] [Fintype Data]
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Equation (16) with arbitrary switch and data weights. The tested assignment
is in the input order of the original circuit. -/
theorem joint_projection (coeffMap : R →+* S)
    (P : Switch → Bool → S) (Y : Data → Bool → S) :
    MvPolynomial.eval₂Hom coeffMap
      (fun cell => (reduction t c h).rep.cellWeight
        (Sum.elim P Y ∘ e.symm) cell.1 cell.2) (nisanWigderson K R k) =
      ∑ u : Switch → Bool, (∏ j, P j (u j)) *
        ∑ x : {x : Data → Bool // Grid.accepted c (Sum.elim u x ∘ e.symm)},
          ∏ i, Y i (x.val i) := by
  have hp := nisanWigderson_joint (reindex c e (reduction t c h))
    (reduction t c h).onPoly coeffMap P Y
  simpa only [reindex_weight] using hp

/-- Giving the chosen switch symbols weight one and the other symbols weight
zero leaves exactly the witnesses accepted for that program. -/
theorem select_program (coeffMap : R →+* S)
    (v : Switch → Bool) (Y : Data → Bool → S) :
    MvPolynomial.eval₂Hom coeffMap
      (fun cell => (reduction t c h).rep.cellWeight
        (Sum.elim (fun j b => if b = v j then 1 else 0) Y ∘ e.symm)
        cell.1 cell.2) (nisanWigderson K R k) =
      ∑ x : {x : Data → Bool // Grid.accepted c (Sum.elim v x ∘ e.symm)},
        ∏ i, Y i (x.val i) := by
  rw [joint_projection t c h e, Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    apply mul_eq_zero_of_left _
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · simp

end Weighted

/-- Each named input row still exposes exactly two distinct symbols, decoded
by their original bit labels. -/
theorem joint_symbols (i : Switch ⊕ Data) :
    ∃ sym : Bool ↪ K,
      (∀ y, (reduction t c h).rep.marked ((reduction t c h).rep.address (e i)) y ↔
        ∃ b, y = sym b) ∧
      ∀ b, (reduction t c h).rep.read (e i) (sym b) = b :=
  (reduction t c h).singleton (e i)

#print axioms joint_projection
#print axioms select_program
#print axioms joint_symbols

end
end DG285.Plane
