import TunedWeights

namespace Andreev.Subfield

open Function Matrix Finset

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  (b : OrbitBasis a) (g : Front a) [DecidableEq K] (t : Tune q)

noncomputable def OrbitBasis.system : Matrix (V × V) (V × V) K :=
  Matrix.of fun ij j => b.effect g t j ij

noncomputable def OrbitBasis.rhs (M : Matrix V V F) (ij : V × V) : K :=
  algebraMap F K (M ij.1 ij.2) - ∑ j : V × V, b.entry g t j 0 ij

theorem OrbitBasis.rhs_fixed (M : Matrix V V F) (ij : V × V) :
    q.σ (b.rhs g t M ij) = b.rhs g t M ij := by
  simp only [OrbitBasis.rhs, map_sub, q.σ.commutes, map_sum, b.entry_fixed]

structure Setting (b : OrbitBasis a) (g : Front a) (t : Tune q) (M : Matrix V V F) where
  l : V × V → K
  fixed : ∀ j, q.σ (l j) = l j
  solve : b.system g t *ᵥ l = b.rhs g t M

variable {b g t} {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.total (i k : V) :
    (∑ j : V × V, b.entry g t j (s.l j) (i,k)) = algebraMap F K (M i k) := by
  have eq := congrFun s.solve (i,k)
  change (∑ j : V × V, b.effect g t j (i,k) * s.l j) =
    algebraMap F K (M i k) - ∑ j : V × V, b.entry g t j 0 (i,k) at eq
  calc
    _ = ∑ j : V × V, (b.effect g t j (i,k) * s.l j + b.entry g t j 0 (i,k)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [b.affine g t j (s.fixed j), mul_comm, add_comm]
    _ = _ := by rw [sum_add_distrib,eq,sub_add_cancel]

#print axioms OrbitBasis.rhs_fixed
#print axioms Setting
#print axioms Setting.total

end Andreev.Subfield
