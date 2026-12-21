import OrderedDual

namespace Andreev.Subfield

open scoped BigOperators

/-- A family of matrices spans if every nonzero matrix detects a family member. -/
theorem matrix_span {K V : Type} [Field K] [Fintype V] {T : Type}
    (a : T → V × V → K)
    (test : ∀ d : V × V → K, d ≠ 0 →
      ∃ t, (∑ j : V, ∑ i : V, d (i, j) * a t (i, j)) ≠ 0) :
    Submodule.span K (Set.range a) = ⊤ := by
  classical
  let W := Submodule.span K (Set.range a)
  have hW : W.dualAnnihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    let basis := Pi.basisFun K (V × V)
    let d : V × V → K := fun p => f (basis p)
    have hpair (x : V × V → K) : f x = ∑ j : V, ∑ i : V, d (i, j) * x (i, j) := by
      calc
        f x = ∑ p : V × V, d p * x p := by
          conv_lhs => rw [← basis.sum_repr x]
          simp [basis, d, mul_comm]
        _ = _ := Fintype.sum_prod_type_right
    have hd : d = 0 := by
      by_contra hn
      obtain ⟨t, ht⟩ := test d hn
      exact ht ((hpair (a t)).symm.trans
        ((Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span (Set.mem_range_self t))))
    ext x
    simp [hpair, hd]
  change W = ⊤
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W), hW,
    Submodule.dualCoannihilator_bot]

end Andreev.Subfield

#print axioms Andreev.Subfield.matrix_span
