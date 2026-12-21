import MatrixReduction

namespace Andreev.Bit

open DG285.Plane Andreev.Network DG285.Membership.FieldInput

variable {w : Construction}

/-- In ordinary mode the forward algorithm is unnecessary. -/
theorem plain_transfer (cells : WordTime BuildInput.word
    (fun i => List.ofFn (entries (index i.f i.monic) (w i))))
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q/3) :
    DecisionComplete (matrixExists u false k) ∧ CountingComplete (matrixCount u false k) := by
  have red := plain_reduction (w := w) u hu cap B hk cells
  obtain ⟨a,b⟩ := matrix_membership u false cap range
  exact ⟨red.decision a,red.counting b⟩

/-- Conditional transfer from the two algorithms in BuildTime.
The existence of a readable table alone does not establish this premise. -/
theorem BuildTime.transfer (h : BuildTime w)
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) (nz : Bool)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q/3) :
    DecisionComplete (matrixExists u nz k) ∧ CountingComplete (matrixCount u nz k) := by
  cases nz with
  | false => exact plain_transfer (w := w) h.cells u hu cap range B hk
  | true =>
    have red := nonzero_reduction u hu cap B hk h
    obtain ⟨a,b⟩ := matrix_membership u true cap range
    exact ⟨red.decision a,red.counting b⟩

theorem BuildTime.johnson_transfer (h : BuildTime w)
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) (nz : Bool) :
    DecisionComplete (matrixExists u nz johnson) ∧
    CountingComplete (matrixCount u nz johnson) := by
  refine h.transfer u hu nz johnson_time ?_ 2 johnson_range
  intro q hq
  have := (johnson_range q hq).2
  omega

#print axioms plain_transfer
#print axioms BuildTime.transfer
#print axioms BuildTime.johnson_transfer

end Andreev.Bit
