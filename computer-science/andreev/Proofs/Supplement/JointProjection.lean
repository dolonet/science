import CataloguePolynomial

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection DG29.NW MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B)

noncomputable def jointPolynomial (R : Type) [Field R] :
    MvPolynomial ((Fin b ⊕ Fin s) × Bool) R :=
  ∑ x : {x // t.openPred x}, ∏ i, (X (i,x.val i) : MvPolynomial _ R)

theorem weight_blocked {S : Type} [CommSemiring S] (P : Fin b → Bool → S) (Y : Fin s → Bool → S)
    (z y : K) (h : ∀ u, (t.read u).matrix z y = false) :
    t.weights P Y (z,y) = 0 := by
  apply t.jointRep.cellWeight_unmarked
  rintro ⟨u,hu⟩
  exact Bool.false_ne_true ((h u).symm.trans hu)

variable [Fintype K]

theorem joint_projection (R : Type) [Field R] :
    IsProjection (nisanWigderson K R k) (t.jointPolynomial R) := by
  let w := fun i a => (X (i,a) : MvPolynomial ((Fin b ⊕ Fin s) × Bool) R)
  refine ⟨fun z => t.jointRep.cellWeight w z.1 z.2,?_,?_⟩
  · intro z
    simp only [Representation.cellWeight]
    split
    · split
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl ⟨1,(map_one C).symm⟩
    · exact Or.inl ⟨0,(map_zero C).symm⟩
  · have h := nisanWigderson_projection t.jointRep t.joint_value (RingHom.id R)
    exact h

#print axioms weight_blocked
#print axioms joint_projection

end Andreev.Cost.Catalogue
