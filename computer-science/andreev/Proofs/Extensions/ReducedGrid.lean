import GridPropagate
import SelectedLines
import OffGrid
import GridBudget

namespace Andreev.Lines

open Polynomial DG285.Plane

variable {F K T I : Type} [Field F] [Fintype F] [Field K] [Fintype T] [DecidableEq T]
  {s : ℕ}

structure GridRows (t : Tower F K) (z : Scheme F s) (U : Finset K) : Prop where
  plane : U ⊆ rows t
  lines : selectedLines t z ⊆ U
  full : ∀ {n : ℕ} (c : DG285.Grid.Circuit n s) (p : K[X]),
    Old U (lists t z c) (D F s) p ↔ Old (rows t) (lists t z c) (D F s) p

/-- This selection is independent of every truth table on the grid. -/
theorem reduced_grid (t : Tower F K) (z : Scheme F s)
    (a : T → K) (inj : Function.Injective a) (count : D F s < Fintype.card T)
    (b : I → F × F) (span :
      Submodule.span K (Set.range (fun i => defect t.σ a (addr t (b i)))) =
      Submodule.span K (Set.range (fun x => defect t.σ a (addr t x))))
    (U : Finset K) (plane : U ⊆ rows t) (lines : selectedLines t z ⊆ U)
    (nodes : ∀ i, a i ∈ U) (test : ∀ i, addr t (b i) ∈ U) : GridRows t z U := by
  refine ⟨plane, lines, ?_⟩
  intro n c p
  refine ⟨fun hp => ⟨hp.1,extend_lists t z c p ?_ ?_⟩,fun hp =>
    ⟨hp.1,fun x hx => hp.2 x (plane hx)⟩⟩
  · intro l r sel
    exact hp.2 _ (lines ((mem_selectedLines t z _).mpr ⟨l,r,rfl,sel⟩))
  · intro l r
    have mem : defect t.σ a (t.pt l r) ∈
        Submodule.span K (Set.range (fun i => defect t.σ a (addr t (b i)))) := by
      rw [span]
      exact Submodule.subset_span ⟨(l,r),rfl⟩
    exact propagate_pair t a inj (fun i => addr t (b i)) p (hp.1.trans_lt count)
      (fun i => listed_pair t z c (hp.2 _ (nodes i)))
      (fun i => listed_pair t z c (hp.2 _ (test i))) _ mem

#print axioms GridRows
#print axioms reduced_grid

end Andreev.Lines
