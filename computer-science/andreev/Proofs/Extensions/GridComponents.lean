import GridRows

namespace Andreev.Lines

open DG285.Plane Polynomial

/-- Squared Frobenius fixes each address and separates the two symbol
coordinates wherever the polynomial takes a paired value. -/
theorem partial_components {F K : Type} [Field F] [Fintype F] [Field K]
    (t : Tower F K) (p : K[X]) :
    ∃ U V : K[X], U.natDegree ≤ p.natDegree ∧ V.natDegree ≤ p.natDegree ∧
      p = U + C t.γ * V ∧ ∀ a b u v : F, p.eval (t.pt a b) = t.pair u v →
        U.eval (t.pt a b) = t.emb u ∧ V.eval (t.pt a b) = t.emb v := by
  let τ := t.σ.comp t.σ
  let δ := τ t.γ - t.γ
  have hδ : δ ≠ 0 := sub_ne_zero.mpr t.outside
  have hfix (a : F) : τ (t.emb a) = t.emb a := by
    simp only [τ, RingHom.comp_apply, t.fix]
  have hpt (a b : F) : τ (t.pt a b) = t.pt a b := by
    simp only [Tower.pt, map_add, map_mul, hfix, τ, RingHom.comp_apply, t.square]
  let V := C δ⁻¹ * (p.map τ - p)
  let U := p - C t.γ * V
  have hVdeg : V.natDegree ≤ p.natDegree :=
    (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le τ p) le_rfl))
  have hUdeg : U.natDegree ≤ p.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le t.γ V).trans hVdeg))
  refine ⟨U, V, hUdeg, hVdeg, (sub_add_cancel p _).symm, ?_⟩
  intro a b u v hp
  have hmap : (p.map τ).eval (t.pt a b) = τ (p.eval (t.pt a b)) := by
    conv_lhs => rw [← hpt a b, eval_map, eval₂_hom]
  have hdiff : (p.map τ).eval (t.pt a b) - p.eval (t.pt a b) = δ * t.emb v := by
    rw [hmap, hp]
    simp only [Tower.pair, map_add, map_mul, hfix, δ]
    ring
  have hV : V.eval (t.pt a b) = t.emb v := by
    rw [show V = C δ⁻¹ * (p.map τ - p) from rfl, eval_mul, eval_C, eval_sub, hdiff,
      inv_mul_cancel_left₀ hδ]
  exact ⟨by simp [U, hV, hp, Tower.pair], hV⟩

end Andreev.Lines

#print axioms Andreev.Lines.partial_components
