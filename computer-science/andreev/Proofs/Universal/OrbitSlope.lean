import ResponseRank
import OrbitBasis

namespace Andreev.Subfield

open Function

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V} (b : OrbitBasis a)

theorem OrbitBasis.last_node (j : V × V) : b.node (j,q.last) = b.w j := by
  rw [OrbitBasis.node, OrbitBasis.t, ← iterate_succ_apply]
  have h : q.last.val.succ = r := by
    change r-1+1 = r
    have := q.length
    omega
  rw [h, q.cycle]

noncomputable def OrbitBasis.slope (d : (V × V) × Fin r → K) (p : V × V → K)
    (u : K) (j ij : V × V) : K :=
  q.response (fun l => 1 / ((a.x ij.1 - b.node (j,l)) * d (j,l)))
    (p j / (b.t j - a.x ij.2)) u

theorem OrbitBasis.pick (d : (V × V) × Fin r → K) (p : V × V → K)
    (hd : ∀ j, d (j,q.last) ≠ 0) (hp : ∀ j, p j ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ LinearIndependent K (b.slope d p u) := by
  let c (j ij : V × V) (l : Fin r) := 1 / ((a.x ij.1 - b.node (j,l)) * d (j,l))
  let z (j ij : V × V) := p j / (b.t j - a.x ij.2)
  apply q.response_rank c z
  · rw [q.card,Fintype.card_prod,← pow_two]
    exact determinant_room a.pos q.length a.fit
  · have eq : (fun j ij => c j ij q.last * z j ij) =
        (fun j ij => (p j / d (j,q.last)) * direction a.x (b.w j) (q.σ (b.w j)) ij) := by
      funext j ij
      simp only [c, z, b.last_node, OrbitBasis.t, direction, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [eq]
    exact scale_columns b.independent _ (fun j => div_ne_zero (hp j) (hd j))

#print axioms OrbitBasis.last_node
#print axioms OrbitBasis.pick

end Andreev.Subfield
