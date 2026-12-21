import ReducedGrid
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Andreev.Lines

open DG285.Plane FiniteDimensional

/-- Adding the chosen test addresses suffices for both grid components. -/
theorem grid_union {F K T I : Type} [Field F] [Fintype F] [Field K] [DecidableEq K]
    [Fintype T] [DecidableEq T] [Fintype I] {s : ℕ}
    (t : Tower F K) (z : Scheme F s) (a : T → K) (inj : Function.Injective a)
    (count : Fintype.card T = D F s + 1) (nodes : ∀ i, a i ∈ selectedLines t z)
    (b : I → F × F) (ind : LinearIndependent K (fun i => defect t.σ a (addr t (b i))))
    (span : Submodule.span K (Set.range (fun i => defect t.σ a (addr t (b i)))) =
      Submodule.span K (Set.range (fun x => defect t.σ a (addr t x)))) :
    let U := selectedLines t z ∪ Finset.univ.image (fun i => addr t (b i))
    GridRows t z U ∧ U.card ≤ (selectedLines t z).card + (D F s + 1) := by
  dsimp only
  have lineMem : selectedLines t z ⊆ rows t := by
    intro x hx
    obtain ⟨l, r, rfl, _⟩ := (mem_selectedLines t z x).mp hx
    exact Finset.mem_map.mpr ⟨(l, r), Finset.mem_univ _, rfl⟩
  have testMem : ∀ i, addr t (b i) ∈ rows t :=
    fun i => Finset.mem_map.mpr ⟨b i, Finset.mem_univ _, rfl⟩
  have plane : selectedLines t z ∪ Finset.univ.image (fun i => addr t (b i)) ⊆ rows t := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact lineMem hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact testMem i
  have degree : D F s < Fintype.card T := count ▸ Nat.lt_succ_self _
  refine ⟨reduced_grid t z a inj degree b span _ plane (Finset.subset_union_left _ _)
    (fun i => Finset.mem_union_left _ (nodes i))
    (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), ?_⟩
  have bound : Fintype.card I ≤ D F s + 1 := by
    simpa only [finrank_pi, count] using ind.fintype_card_le_finrank
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    (Finset.card_image_le.trans (by simpa only [Finset.card_univ] using bound)) _)

#print axioms Andreev.Lines.grid_union

end Andreev.Lines
