import PacketValues

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V} (b : OrbitBasis a)

theorem OrbitBasis.back_unique (y : V × V → K) : ∃! p, b.Back y p := by
  classical
  let values : (V × V) × Fin r → K := fun (j, l) => q.step l.val (y j)
  let data := Function.extend b.node values (fun _ => 0)
  have at_node (t : (V × V) × Fin r) : data (b.node t) = values t :=
    b.inj.extend_apply values _ t
  obtain ⟨p, ⟨hdeg, heval⟩, huniq⟩ := interpolate_unique b.B data
  refine ⟨p, ⟨hdeg, fun j l => (heval _ (b.mem (j, l))).trans (at_node (j, l))⟩, ?_⟩
  rintro f ⟨hdeg', hfit⟩
  refine huniq f ⟨hdeg', ?_⟩
  intro z hz
  obtain ⟨⟨j, l⟩, _, rfl⟩ := mem_map.mp hz
  exact (hfit j l).trans (at_node (j, l)).symm

theorem OrbitBasis.back_eval [DecidableEq K] {y : V × V → K} {p : K[X]}
    (h : b.Back y p) (i : V) :
    p.eval (a.x i) / nodalValue b.B (a.x i) =
      ∑ j : V × V, ∑ l : Fin r, b.backWeight i j l * q.step l.val (y j) := by
  rw [off_nodes b.B h.1 (b.base_out i), mul_div_cancel_left₀ _ (nodalValue_ne_zero (b.base_out i))]
  rw [OrbitBasis.B, sum_map, Fintype.sum_prod_type]
  simp only [Function.Embedding.coeFn_mk]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  rw [h.2, OrbitBasis.backWeight, one_div, div_eq_mul_inv, mul_comm]
  rfl

theorem OrbitBasis.back_fixed {y : V × V → K} {p : K[X]} (h : b.Back y p) :
    ∀ z, p.eval (q.σ z) = q.σ (p.eval z) := by
  apply q.fixed_interp h.1
  intro z hz
  obtain ⟨⟨j, l⟩, _, rfl⟩ := mem_map.mp hz
  have next_node : q.σ (b.node (j, l)) = b.node (j, orbitNext q.length l) :=
    (q.orbit_next (b.t j) l).symm
  change p.eval (q.σ (b.node (j, l))) = q.σ (p.eval (b.node (j, l)))
  rw [next_node, h.2, h.2, q.step_apply, q.step_apply, q.orbit_next]

#print axioms Andreev.Subfield.OrbitBasis.back_unique
#print axioms Andreev.Subfield.OrbitBasis.back_eval
#print axioms Andreev.Subfield.OrbitBasis.back_fixed

end Andreev.Subfield
