import Plane

namespace DG285.Plane.Tower

open Polynomial
open scoped BigOperators

noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K]

/-- The basis polynomial at a node is the product over all other nodes. -/
private def lagrangeBasis {s : ℕ} (A : Fin s ↪ F) (i : Fin s) : F[X] :=
  ∏ j ∈ Finset.univ.erase i, C ((A i - A j)⁻¹) * (X - C (A j))

private theorem eval_lagrangeBasis {s : ℕ} (A : Fin s ↪ F) (i k : Fin s) :
    (lagrangeBasis A i).eval (A k) = if i = k then 1 else 0 := by
  rw [lagrangeBasis, eval_prod]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  by_cases h : i = k
  · subst k
    simp only [if_pos rfl]
    apply Finset.prod_eq_one
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hne : A i - A j ≠ 0 := sub_ne_zero.mpr (fun he => hji (A.injective he).symm)
    exact inv_mul_cancel hne
  · rw [if_neg h]
    have hk : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
    exact Finset.prod_eq_zero hk (by simp)

private theorem lagrange {s : ℕ} (hs : 0 < s) (A : Fin s ↪ F) (u : Fin s → F) :
    ∃ U : F[X], U.natDegree < s ∧ ∀ i, U.eval (A i) = u i := by
  refine ⟨∑ i, C (u i) * lagrangeBasis A i, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (Nat.sub_lt hs Nat.zero_lt_one)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    unfold lagrangeBasis
    refine (natDegree_prod_le _ _).trans ?_
    have hcard : (∑ _j ∈ Finset.univ.erase i, (1 : ℕ)) = s - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [← hcard]
    apply Finset.sum_le_sum
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro k
    simp only [eval_finset_sum, eval_mul, eval_C, eval_lagrangeBasis, mul_ite, mul_one, mul_zero]
    simp

variable (t : Tower F K)

private theorem point_pow (a b : F) :
    (t.pt a b) ^ Fintype.card F = t.emb a + t.σ t.ω * t.emb b := by
  rw [← t.pow]
  simp only [pt, map_add, map_mul, t.fix]

/-- The two coordinate polynomials recover the coefficients of 1 and ω. -/
private theorem coordinates :
    ∃ R S : K[X],
      R.natDegree ≤ Fintype.card F ∧ S.natDegree ≤ Fintype.card F ∧
      (∀ a b, R.eval (t.pt a b) = t.emb a) ∧
      (∀ a b, S.eval (t.pt a b) = t.emb b) := by
  let P := Fintype.card F
  let δ := t.σ t.ω - t.ω
  have hδ : δ ≠ 0 := sub_ne_zero.mpr t.moving
  have hX : (X : K[X]).natDegree ≤ P := by
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have hpow : ((X : K[X]) ^ P).natDegree ≤ P := by
    rw [natDegree_X_pow]
  have hlinear (c : K) : (C c * X).natDegree ≤ P :=
    (natDegree_C_mul_le _ _).trans hX
  have hpower (c : K) : (C c * X ^ P).natDegree ≤ P :=
    (natDegree_C_mul_le _ _).trans hpow
  refine ⟨C δ⁻¹ * (C (t.σ t.ω) * X - C t.ω * X ^ P),
    C δ⁻¹ * (X ^ P - X), ?_, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (hlinear _) (hpower _)))
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le hpow hX))
  · intro a b
    dsimp only [P]
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_pow, point_pow]
    rw [pt]
    field_simp [hδ]
    dsimp only [δ]
    ring
  · intro a b
    dsimp only [P]
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_pow, point_pow]
    rw [pt]
    field_simp [hδ]
    dsimp only [δ]
    ring

/-- D.1 interpolation existence at the selected rows and columns. -/
theorem interpolate {s : ℕ} (hs : 0 < s) (A B : Fin s ↪ F) (u v : Fin s → F) :
    ∃ (p : K[X]) (f g : F → F → F), p.natDegree ≤ Fintype.card F * (s - 1) ∧
      t.Fits p f g ∧ (∀ i b, f (A i) b = u i) ∧ (∀ j a, g a (B j) = v j) := by
  obtain ⟨U, hU, hAu⟩ := lagrange hs A u
  obtain ⟨V, hV, hBv⟩ := lagrange hs B v
  obtain ⟨R, S, hR, hS, hReval, hSeval⟩ := coordinates t
  refine ⟨(U.map t.emb).comp R + C t.γ * (V.map t.emb).comp S,
    fun a _ => U.eval a, fun _ b => V.eval b, ?_, ?_, fun i _ => hAu i, fun j _ => hBv j⟩
  · apply (natDegree_add_le _ _).trans
    rw [mul_comm (Fintype.card F)]
    apply max_le
    · exact natDegree_comp_le.trans
        (mul_le_mul' ((natDegree_map_le _ _).trans (Nat.le_sub_one_of_lt hU)) hR)
    · apply (natDegree_C_mul_le _ _).trans
      exact natDegree_comp_le.trans
        (mul_le_mul' ((natDegree_map_le _ _).trans (Nat.le_sub_one_of_lt hV)) hS)
  · intro a b
    simp only [eval_add, eval_mul, eval_C, eval_comp, hReval, hSeval, eval_map, eval₂_at_apply, pair]

#print axioms interpolate

end
end DG285.Plane.Tower
