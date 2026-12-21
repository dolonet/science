import Plane

namespace DG285.Plane.Tower

open Polynomial

noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] (t : Tower F K) {s : ℕ}

private theorem injective_of_moving (τ : K →+* K) (z : K)
    (hfix : ∀ a, τ (t.emb a) = t.emb a) (hz : τ z ≠ z) :
    Function.Injective (fun w : F × F => t.emb w.1 + z * t.emb w.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ heq
  change t.emb a + z * t.emb b = t.emb c + z * t.emb d at heq
  have hτ := congrArg τ heq
  simp only [map_add, map_mul, hfix] at hτ
  have hbd : (τ z - z) * (t.emb b - t.emb d) = 0 := by
    linear_combination hτ - heq
  have hb : b = d :=
    t.emb.injective (sub_eq_zero.mp ((mul_eq_zero.mp hbd).resolve_left (sub_ne_zero.mpr hz)))
  subst d
  exact Prod.ext (t.emb.injective (add_right_cancel heq)) rfl

theorem pt_inj : Function.Injective (fun w : F × F => t.pt w.1 w.2) :=
  t.injective_of_moving t.σ t.ω t.fix t.moving

theorem pair_inj : Function.Injective (fun w : F × F => t.pair w.1 w.2) :=
  t.injective_of_moving (t.σ.comp t.σ) t.γ
    (fun a => by simp only [RingHom.comp_apply, t.fix]) t.outside

/-- Apply the squared Frobenius coefficientwise and subtract to recover the
second component. The squared Frobenius fixes each address. -/
private theorem components_decomposition (p : K[X]) (f g : F → F → F)
    (h : t.Fits p f g) :
    ∃ U V : K[X], U.natDegree ≤ p.natDegree ∧ V.natDegree ≤ p.natDegree ∧
      (∀ a b, U.eval (t.pt a b) = t.emb (f a b)) ∧
      (∀ a b, V.eval (t.pt a b) = t.emb (g a b)) ∧ p = U + C t.γ * V := by
  let τ := t.σ.comp t.σ
  let δ := τ t.γ - t.γ
  have hδ : δ ≠ 0 := sub_ne_zero.mpr t.outside
  have hfix (a : F) : τ (t.emb a) = t.emb a := by
    simp only [τ, RingHom.comp_apply, t.fix]
  have hpt (a b : F) : τ (t.pt a b) = t.pt a b := by
    simp only [pt, map_add, map_mul, hfix, τ, RingHom.comp_apply, t.square]
  let V := C δ⁻¹ * (p.map τ - p)
  let U := p - C t.γ * V
  have hVdeg : V.natDegree ≤ p.natDegree := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le τ p) le_rfl)
  have hUdeg : U.natDegree ≤ p.natDegree := by
    exact (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le t.γ V).trans hVdeg))
  have hV (a b : F) : V.eval (t.pt a b) = t.emb (g a b) := by
    have hmap : (p.map τ).eval (t.pt a b) = τ (p.eval (t.pt a b)) := by
      conv_lhs => rw [← hpt a b, eval_map, eval₂_hom]
    have hdiff :
        (p.map τ).eval (t.pt a b) - p.eval (t.pt a b) = δ * t.emb (g a b) := by
      rw [hmap, h a b]
      simp only [pair, map_add, map_mul, hfix, δ]
      ring
    rw [show V = C δ⁻¹ * (p.map τ - p) from rfl, eval_mul, eval_C, eval_sub, hdiff,
      inv_mul_cancel_left₀ hδ]
  have hU (a b : F) : U.eval (t.pt a b) = t.emb (f a b) := by
    simp [U, hV, h a b, pair]
  exact ⟨U, V, hUdeg, hVdeg, hU, hV, (sub_add_cancel p _).symm⟩

theorem components (p : K[X]) (f g : F → F → F) (h : t.Fits p f g) :
    ∃ U V : K[X], U.natDegree ≤ p.natDegree ∧ V.natDegree ≤ p.natDegree ∧
      (∀ a b, U.eval (t.pt a b) = t.emb (f a b)) ∧
      (∀ a b, V.eval (t.pt a b) = t.emb (g a b)) := by
  obtain ⟨U, V, hUdeg, hVdeg, hU, hV, _⟩ := t.components_decomposition p f g h
  exact ⟨U, V, hUdeg, hVdeg, hU, hV⟩

/-- The selected rows determine the first component and the selected columns
determine the second component. -/
theorem fits_unique (hs : 0 < s) (A B : Fin s ↪ F) {p q : K[X]}
    {f g f' g' : F → F → F}
    (hp : p.natDegree ≤ Fintype.card F * (s - 1))
    (hq : q.natDegree ≤ Fintype.card F * (s - 1))
    (h : t.Fits p f g) (h' : t.Fits q f' g')
    (hr : ∀ i b, f (A i) b = f' (A i) b)
    (hc : ∀ j a, g a (B j) = g' a (B j)) :
    p = q := by
  classical
  obtain ⟨U, V, hUdeg, hVdeg, hU, hV, hpUV⟩ := t.components_decomposition p f g h
  obtain ⟨U', V', hUdeg', hVdeg', hU', hV', hqUV⟩ := t.components_decomposition q f' g' h'
  let coords : F × F ↪ K := ⟨fun w => t.pt w.1 w.2, t.pt_inj⟩
  let swapped : F × F ↪ K := (Equiv.prodComm F F).toEmbedding.trans coords
  have hP : 0 < Fintype.card F := Fintype.card_pos
  have hcard (E : Fin s ↪ F) : (Finset.univ.map E).card = s := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hrow : U = U' := by
    apply DG285.Lines.eq_on_selected_lines coords (Finset.univ.map A) Finset.univ
      (hcard A) Finset.card_univ hs hP U U' (hUdeg.trans hp) (hUdeg'.trans hq)
    intro a ha b _
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    change U.eval (t.pt (A i) b) = U'.eval (t.pt (A i) b)
    rw [hU, hU', hr]
  have hcol : V = V' := by
    apply DG285.Lines.eq_on_selected_lines swapped (Finset.univ.map B) Finset.univ
      (hcard B) Finset.card_univ hs hP V V' (hVdeg.trans hp) (hVdeg'.trans hq)
    intro b hb a _
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    change V.eval (t.pt a (B j)) = V'.eval (t.pt a (B j))
    rw [hV, hV', hc]
  rw [hpUV, hqUV, hrow, hcol]

#print axioms pt_inj
#print axioms pair_inj
#print axioms components
#print axioms fits_unique

end

end DG285.Plane.Tower
