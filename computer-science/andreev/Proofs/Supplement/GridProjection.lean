import Reduction

namespace Andreev.Lines

open DG285.Plane Andreev.Projection
open scoped BigOperators Classical

/-- The grid projection with an equivalent choice of accepting predicate. -/
theorem grid_projection {n s k : ℕ} {K : Type} [Field K] [Fintype K]
    (c : DG285.Grid.Circuit n s) (a : Result K c k)
    (acc : (Fin n → Bool) → Prop) (eq : ∀ b, DG285.Grid.accepted c b ↔ acc b)
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) :
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
      (fun cell => a.rep.cellWeight (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
      (nisanWigderson K R k) =
    ∑ x : {x // acc x}, ∏ i,
      (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) S) := by
  rw [nisanWigderson_projection a.rep a.onPoly φ]
  let e : {x // a.rep.accepts x} ≃ {x // acc x} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by intro x; simpa only [a.onBits] using eq x)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable {n s k : ℕ} {K : Type} [Field K]
    {c : DG285.Grid.Circuit n s} (a : Result K c k)

/-- Each bit has one marked cell at its input address with the specified readout. -/
theorem grid_variable_cell (i : Fin n) (b : Bool) :
    ∃! cell : K × K,
      cell.1 = a.rep.address i ∧ a.rep.marked cell.1 cell.2 ∧ a.rep.read i cell.2 = b := by
  obtain ⟨sym, marked, read⟩ := a.singleton i
  refine ⟨(a.rep.address i, sym b), ⟨rfl, (marked _).mpr ⟨b, rfl⟩, read b⟩, ?_⟩
  rintro ⟨row, col⟩ ⟨hrow, hmarked, hread⟩
  change row = a.rep.address i at hrow
  subst row
  obtain ⟨b', rfl⟩ := (marked col).mp hmarked
  rw [read] at hread
  simp only [hread]

/-- Forbidden cells map to zero and marked cells off the input addresses map to one.
Over a nontrivial semiring, variable weights detect exactly the corresponding cells. -/
theorem grid_cellWeight_eq_X {S : Type*} [CommSemiring S] [Nontrivial S]
    (i : Fin n) (b : Bool) (cell : K × K) :
    a.rep.cellWeight (fun j d => MvPolynomial.X (j,d)) cell.1 cell.2 =
        (MvPolynomial.X (i,b) : MvPolynomial (Fin n × Bool) S) ↔
      cell.1 = a.rep.address i ∧ a.rep.marked cell.1 cell.2 ∧ a.rep.read i cell.2 = b := by
  rcases cell with ⟨row, col⟩
  by_cases hm : a.rep.marked row col
  · by_cases hr : ∃ j, a.rep.address j = row
    · obtain ⟨j, rfl⟩ := hr
      rw [a.rep.cellWeight_marked_address _ j hm, MvPolynomial.X_inj]
      constructor
      · intro h
        cases h
        exact ⟨rfl, hm, rfl⟩
      · rintro ⟨h, _, hread⟩
        have hji := a.rep.address.injective h
        subst j
        exact Prod.ext rfl hread
    · rw [a.rep.cellWeight_marked_other _ hm hr]
      refine iff_of_false (fun h => (one_ne_zero : (1 : S) ≠ 0) ?_) (fun h => hr ⟨i, h.1.symm⟩)
      simpa using congrArg MvPolynomial.constantCoeff h
  · rw [a.rep.cellWeight_unmarked _ hm]
    exact iff_of_false (fun h => MvPolynomial.X_ne_zero _ h.symm) (fun h => hm h.2.1)

/-- The substitution uses each target variable at exactly one source cell. -/
theorem grid_variable_substitution {S : Type*} [CommSemiring S] [Nontrivial S]
    (i : Fin n) (b : Bool) :
    ∃! cell : K × K,
      a.rep.cellWeight (fun j d => MvPolynomial.X (j,d)) cell.1 cell.2 =
        (MvPolynomial.X (i,b) : MvPolynomial (Fin n × Bool) S) := by
  simp only [grid_cellWeight_eq_X]
  exact grid_variable_cell a i b

#print axioms Andreev.Lines.grid_projection
#print axioms Andreev.Lines.grid_variable_cell
#print axioms Andreev.Lines.grid_cellWeight_eq_X
#print axioms Andreev.Lines.grid_variable_substitution

end Andreev.Lines
