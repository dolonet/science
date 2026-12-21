import Tours

namespace Andreev.Cuts

open DG285.HCProjection
open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private def arcEmbedding (σ : Equiv.Perm V) : V ↪ Arc V :=
  ⟨fun i => (i, σ i), fun _ _ h => congrArg Prod.fst h⟩

private theorem mem_tour_arcs (σ : Equiv.Perm V) (v w : V) :
    (v, w) ∈ Finset.univ.map (arcEmbedding σ) ↔ σ v = w := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hv : i = v := congrArg Prod.fst hi
    subst i
    exact congrArg Prod.snd hi
  · intro h
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, Prod.ext rfl h⟩

/-- A cyclic successor permutation and its directed arc set determine each other. -/
noncomputable def hamiltonianToursEquiv (root : V) :
    {C : Finset (Arc V) // Hamiltonian root C} ≃ Tours root where
  toFun C := ⟨Classical.choose C.property, (Classical.choose_spec C.property).1⟩
  invFun σ :=
    ⟨Finset.univ.map (arcEmbedding σ.val), σ.val, σ.property, mem_tour_arcs σ.val⟩
  left_inv C := by
    apply Subtype.ext
    ext ⟨v, w⟩
    exact (mem_tour_arcs _ v w).trans ((Classical.choose_spec C.property).2 v w).symm
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    have cycle : Hamiltonian root (Finset.univ.map (arcEmbedding σ.val)) :=
      ⟨σ.val, σ.property, mem_tour_arcs σ.val⟩
    exact ((Classical.choose_spec cycle).2 v (σ.val v)).mp
      ((mem_tour_arcs σ.val v (σ.val v)).mpr rfl)

theorem tour_polynomial (root : V) (F : Type) [Field F] :
    hamiltonianPolynomial root F = words F (nextCity root) := by
  classical
  unfold hamiltonianPolynomial words
  refine (Fintype.sum_equiv (hamiltonianToursEquiv root).symm _ _ ?_).symm
  intro σ
  change (∏ i, MvPolynomial.X (i, σ.val i) : MvPolynomial (Arc V) F) =
    ∏ e ∈ Finset.univ.map (arcEmbedding σ.val), MvPolynomial.X e
  rw [Finset.prod_map]
  rfl

#print axioms Andreev.Cuts.hamiltonianToursEquiv
#print axioms Andreev.Cuts.tour_polynomial

end Andreev.Cuts
