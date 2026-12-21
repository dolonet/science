import CubicSides

open scoped BigOperators
open FiniteDimensional

namespace Andreev.Trace

/-- If deleting fewer denominator classes than the dimension leaves a spanning
family, one can choose a basis using each denominator at most once. -/
theorem greedy_basis {F V A B : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U : Submodule F V) (den : A → B) (col : A → V)
    (h : ∀ S : Finset B, S.card < finrank F U →
      Submodule.span F (col '' {a | den a ∉ S}) = U) :
    ∃ f : Fin (finrank F U) → A, Function.Injective (den ∘ f) ∧
      ∃ e : (Fin (finrank F U) → F) ≃ ↥U,
        ∀ b, (e b).val = ∑ i, b i • col (f i) := by
  classical
  have select : ∀ n ≤ finrank F U, ∃ f : Fin n → A,
      Function.Injective (den ∘ f) ∧ LinearIndependent F (col ∘ f) ∧
        ∀ i, col (f i) ∈ U := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
    | succ n ih =>
        intro hn
        have hnlt : n < finrank F U := hn
        obtain ⟨f, hden, hli, hcol⟩ := ih hnlt.le
        let S : Finset B := Finset.univ.image (den ∘ f)
        have hcard : S.card ≤ n := by
          calc
            S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
            _ = n := by simp
        have hremaining := h S (hcard.trans_lt hnlt)
        let W := Submodule.span F (Set.range (col ∘ f))
        have hdim : finrank F W = n := by
          simpa only [W, Fintype.card_fin] using finrank_span_eq_card hli
        -- Otherwise all remaining columns would span a submodule of W.
        have hexists : ∃ a : A, den a ∉ S ∧ col a ∉ W := by
          by_contra hnone
          have hle : U ≤ W := by
            rw [← hremaining]
            apply Submodule.span_le.mpr
            rintro _ ⟨a, ha, rfl⟩
            exact Classical.not_not.mp (fun hnmem => hnone ⟨a, ha, hnmem⟩)
          exact (not_le_of_gt hnlt) (hdim ▸ Submodule.finrank_mono hle)
        obtain ⟨a, ha, haW⟩ := hexists
        have haU : col a ∈ U := by
          rw [← hremaining]
          exact Submodule.subset_span ⟨a, ha, rfl⟩
        refine ⟨Fin.cons a f, ?_, ?_, ?_⟩
        · rw [Fin.comp_cons, Fin.cons_injective_iff]
          refine ⟨?_, hden⟩
          rintro ⟨i, hi⟩
          exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        · rw [Fin.comp_cons]
          exact hli.fin_cons haW
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero] using haU
          · simpa only [Fin.cons_succ] using hcol j
  obtain ⟨f, hden, hli, hcol⟩ := select (finrank F U) le_rfl
  let W := Submodule.span F (Set.range (col ∘ f))
  have hWU : W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hcol i
  have hdim : finrank F W = finrank F U := by
    simpa only [W, Fintype.card_fin] using finrank_span_eq_card hli
  have hEq : W = U := eq_of_le_of_finrank_eq hWU hdim
  let basis : Basis (Fin (finrank F U)) F W := Basis.span hli
  let transfer := LinearEquiv.ofEq W U hEq
  refine ⟨f, hden, basis.equivFun.symm.toEquiv.trans transfer.toEquiv, ?_⟩
  intro b
  change ((transfer (basis.equivFun.symm b) : U) : V) = _
  rw [LinearEquiv.coe_ofEq_apply, basis.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Submodule.coe_smul, basis, Basis.span_apply, Function.comp_apply]

#print axioms greedy_basis

end Andreev.Trace
