import ReducedGrid
import PrefixBasis

namespace Andreev.Lines

open DG285.Plane Andreev.Bit

theorem grid_basis {F K T : Type} [Field F] [Fintype F] [Field K] [Fintype T] [DecidableEq T]
    (t : Tower F K) (a : T → K) :
    ∃ (n : ℕ) (b : Fin n → F × F),
      LinearIndependent K (fun i => defect t.σ a (addr t (b i))) ∧
      Submodule.span K (Set.range (fun i => defect t.σ a (addr t (b i)))) =
        Submodule.span K (Set.range (fun x => defect t.σ a (addr t x))) := by
  classical
  let f := Numbering.ofEquiv (Fintype.equivFin (F × F)).symm
  let columns := fun x : F × F => defect t.σ a (addr t x)
  let Selected := {x // leadingCol f columns x}
  let e := (Fintype.equivFin Selected).symm
  refine ⟨_, fun i => (e i).val, (leadingCol_linearIndependent f columns).comp e e.injective, ?_⟩
  change Submodule.span K (Set.range ((fun x : Selected => columns x.val) ∘ e)) =
    Submodule.span K (Set.range columns)
  rw [e.surjective.range_comp, leadingCol_span f columns]

end Andreev.Lines

#print axioms Andreev.Lines.grid_basis
