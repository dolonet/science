import PacketValues
import OrbitRule

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  (b : OrbitBasis a) [DecidableEq K]

noncomputable def OrbitBasis.share (i : V) (j : V × V) (y : K) :=
  ∑ l : Fin r, b.backWeight i j l * q.step l.val y

theorem OrbitBasis.share_fixed (i : V) (j : V × V) (y : K) :
    q.σ (b.share i j y) = b.share i j y := by
  let term (l : Fin r) := b.backWeight i j l * q.step l.val y
  have shift (l : Fin r) : q.σ (term l) = term (orbitNext q.length l) := by
    have next : q.σ (b.node (j,l)) = b.node (j,orbitNext q.length l) :=
      (q.orbit_next _ l).symm
    simp only [term, OrbitBasis.backWeight, map_mul, map_div₀, map_one, map_sub,
      q.node_slope b.stable, a.fix, next, q.step_apply, q.orbit_next]
  change q.σ (∑ l, term l) = ∑ l, term l
  simp only [map_sum,shift]
  exact Equiv.sum_comp (orbitNext q.length) term

theorem OrbitBasis.share_add (i : V) (j : V × V) (y z : K) :
    b.share i j (y+z) = b.share i j y + b.share i j z := by
  simp only [OrbitBasis.share, map_add, mul_add, sum_add_distrib]

theorem OrbitBasis.share_mul {s : K} (hs : q.σ s = s) (i : V) (j : V × V) (y : K) :
    b.share i j (s*y) = s * b.share i j y := by
  simp only [OrbitBasis.share, map_mul, q.step_fix hs, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem OrbitBasis.share_read (t : Tune q) {l : K} (hl : q.σ l = l)
    (i : V) (j : V × V) (y : K) :
    b.share i j (t.read l y) = b.share i j (t.read 0 y) +
      l * q.response (b.backWeight i j) (t.delta^2 * y) t.u := by
  rw [t.change hl, b.share_add, b.share_mul hl]
  simp only [OrbitBasis.share, Extension.response, map_mul, q.step_fix (q.tr_fixed _), mul_assoc]

#print axioms OrbitBasis.share_fixed
#print axioms OrbitBasis.share_add
#print axioms OrbitBasis.share_mul
#print axioms OrbitBasis.share_read

end Andreev.Subfield
