import CatalogueRepresentation

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection DG29.NW
open scoped Classical BigOperators

variable {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B)
  {R S : Type*} [CommSemiring R] [CommSemiring S]

noncomputable def weights (P : Fin b → Bool → S) (Y : Fin s → Bool → S) (z : K × K) : S :=
  t.jointRep.cellWeight (Sum.elim P Y) z.1 z.2

theorem weight_label (P : Fin b → Bool → S) (Y : Fin s → Bool → S)
    (i : Fin b ⊕ Fin s) (a : Bool) {y : K} (h : y ∈ t.jointLists.symbols i a) :
    t.weights P Y (t.jointAddress i,y) = Sum.elim P Y i a := by
  have hm : t.jointRep.marked (t.jointRep.address i) y := by
    apply (t.jointLists.partition i y).mpr
    cases a
    · exact Or.inl h
    · exact Or.inr h
  have he : t.jointRep.read i y = a :=
    DG29.NW.LabeledLists.read_of_mem (table := t.openTable) t.jointLists h
  exact (t.jointRep.cellWeight_marked_address (Sum.elim P Y) i hm).trans (by rw [he])

theorem weight_fixed (P : Fin b → Bool → S) (Y : Fin s → Bool → S)
    (z y : K) (h : ∀ i, t.jointAddress i ≠ z) (u : Input b) :
    t.weights P Y (z,y) = if (t.read u).matrix z y then 1 else 0 := by
  have eq : ∀ v, (t.read v).matrix z = (t.read u).matrix z :=
    fun v => t.fixed v u z (fun j => h (.inl j))
  split
  · next hy =>
      exact t.jointRep.cellWeight_marked_other _ (show t.jointRep.marked z y from ⟨u,hy⟩)
        (fun w => w.elim fun i hi => h i hi)
  · next hy =>
      apply t.jointRep.cellWeight_unmarked
      rintro ⟨v,hv⟩
      exact hy (by rw [← eq v]; exact hv)

variable [Fintype K]

theorem joint_identity (coeffMap : R →+* S)
    (P : Fin b → Bool → S) (Y : Fin s → Bool → S) :
    MvPolynomial.eval₂Hom coeffMap (t.weights P Y) (nisanWigderson K R k) =
      ∑ u : Fin b → Bool, (∏ j, P j (u j)) *
        ∑ x : {x : Fin s → Bool // t.pred u x}, ∏ i, Y i (x.val i) :=
  by
    unfold weights
    rw [nisanWigderson_joint t.jointRep t.joint_value]
    simp only [t.joint_pred]
    apply Finset.sum_congr
    · ext; simp
    intro u _
    apply congrArg ((∏ j, P j (u j)) * ·)
    apply Finset.sum_congr
    · ext; simp
    · intro x _; rfl

theorem pin_identity (coeffMap : R →+* S) (v : Input b) (Y : Fin s → Bool → S) :
    MvPolynomial.eval₂Hom coeffMap
      (t.weights (fun j a => if a = v j then 1 else 0) Y) (nisanWigderson K R k) =
        ∑ x : {x : Fin s → Bool // t.pred v x}, ∏ i, Y i (x.val i) := by
  rw [t.joint_identity, Finset.sum_eq_single v]
  · simp
  · intro u _ h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply mul_eq_zero_of_left _
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · simp

#print axioms weight_label
#print axioms weight_fixed
#print axioms joint_identity
#print axioms pin_identity

end Andreev.Cost.Catalogue
