import TunedWeights
import FrontWeights
import BackWeights

namespace Andreev.Subfield

open Finset Polynomial Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  (b : OrbitBasis a) (g : Front a) [DecidableEq K]

theorem OrbitBasis.read_combination (t : Tune q) (l : V × V → K)
    {v : V → K} (hv : ∀ i, q.σ (v i) = v i) {f p : K[X]} (hf : g.Data v f)
    (hp : b.Back (fun j => t.read (l j) (f.eval (b.t j))) p) (i : V) :
    p.eval (a.x i) / nodalValue b.B (a.x i) =
      ∑ k : V, v k * ∑ j : V × V, b.entry g t j (l j) (i, k) := by
  rw [b.back_eval hp]
  change (∑ j : V × V, b.share i j (t.read (l j) (f.eval (b.t j)))) = _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let readShare : K →+ K :=
    { toFun := fun y => b.share i j (t.read (l j) y)
      map_zero' := by simp [Tune.read, OrbitBasis.share, Extension.tr]
      map_add' := by
        intro y z
        dsimp only
        rw [t.read_add, b.share_add] }
  change readShare (f.eval (b.t j)) = _
  rw [g.data_eval hf (b.t_out g j), map_sum]
  apply sum_congr rfl
  intro k _
  change b.share i j (t.read (l j) (v k * g.weight (b.t j) k)) = _
  rw [t.read_mul (hv k), b.share_mul (hv k)]
  rfl

#print axioms Andreev.Subfield.OrbitBasis.read_combination

end Andreev.Subfield
