import PacketNodes
import FixedInterp
import FixedFactors

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  (g : Front a) (b : OrbitBasis a)

theorem Front.stable (z : K) (h : z ∈ g.A) : q.σ z ∈ g.A := by
  rwa [g.fixed z h]

theorem OrbitBasis.scale_fixed (i : V) :
    q.σ (nodalValue b.B (a.x i)) = nodalValue b.B (a.x i) := by
  rw [q.node_value b.stable, a.fix]

theorem OrbitBasis.base_out (i : V) : a.x i ∉ b.B := by
  intro h
  obtain ⟨p,_,hp⟩ := mem_map.mp h
  have he : b.node p = a.x i := hp
  exact b.off p (by rw [he,a.fix])

def OrbitBasis.Back (y : V × V → K) (p : K[X]) : Prop :=
  p ∈ degreeLT K b.B.card ∧ ∀ j l, p.eval (b.node (j,l)) = q.step l.val (y j)

noncomputable def OrbitBasis.backWeight [DecidableEq K] (i : V) (j : V × V) (l : Fin r) : K :=
  1 / ((a.x i - b.node (j,l)) * nodalSlope b.B (b.node (j,l)))

variable [DecidableEq K]

theorem Front.scale_fixed (i : V) :
    q.σ (nodalSlope g.A (a.x i)) = nodalSlope g.A (a.x i) := by
  rw [q.node_slope g.stable, a.fix]

def Front.Data (v : V → K) (p : K[X]) : Prop :=
  p ∈ degreeLT K g.A.card ∧
  (∀ i, p.eval (a.x i) = nodalSlope g.A (a.x i) * v i) ∧
  ∀ z ∈ g.A, (∀ i, a.x i ≠ z) → p.eval z = 0

noncomputable def Front.weight (x : K) (i : V) := nodalValue g.A x / (x - a.x i)

#print axioms Front.stable
#print axioms OrbitBasis.scale_fixed
#print axioms OrbitBasis.base_out
#print axioms OrbitBasis.Back
#print axioms Front.scale_fixed
#print axioms Front.Data

end Andreev.Subfield
