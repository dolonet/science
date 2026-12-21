import PaperMatrices
import NearScoped
import CubeComplete

namespace Andreev.Paper

open Andreev.Bit

/-- Corollary 4. A cap machine only needs to work at the positive powers
of the given prime. The binary cube-root instance requires no premises. -/
theorem corollary4 :
    (∀ u nz k, MatrixMeaning u nz k) ∧
    (∀ (p : ℕ) [Fact p.Prime] (nz : Bool) (θ : ℝ), 0 < θ →
      ∀ k : ℕ → ℕ, WordTime (fun h : {h : ℕ // 0 < h} => marks (p ^ h.val))
        (fun h => marks (k (p ^ h.val))) →
      (∀ h : ℕ, 0 < h → k (p ^ h) < p ^ h) → ∀ B : ℕ,
      (∀ h : ℕ, 0 < h → B ≤ p ^ h →
        ((p ^ h : ℕ) : ℝ) ^ θ ≤ min ((k (p ^ h) : ℝ) + 1) (((p ^ h : ℕ) : ℝ) - k (p ^ h))) →
      DecisionComplete (matrixExists (.powers p) nz k) ∧
        CountingComplete (matrixCount (.powers p) nz k)) ∧
    ∀ nz : Bool, DecisionComplete (matrixExists (.powers 2) nz cubeCap) ∧
      CountingComplete (matrixCount (.powers 2) nz cubeCap) :=
  ⟨matrixMeaning,fun p _ nz _ pos _ cap range B gap =>
    near_powers_scoped p nz pos cap range B gap,binary_cube_complete⟩

#print axioms corollary4

end Andreev.Paper
