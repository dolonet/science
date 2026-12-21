import FractionPool

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

private theorem eq_of_all_evals {K : Type} [Field K] [Fintype K] {p q : Polynomial K}
    (hp : p.natDegree < Fintype.card K) (hq : q.natDegree < Fintype.card K)
    (h : ∀ r, p.eval r = q.eval r) : p = q := by
  classical
  by_contra hne
  have hn : p - q ≠ 0 := sub_ne_zero.mpr hne
  have roots : (Finset.univ : Finset K).val ⊆ (p - q).roots := by
    intro r _
    exact (mem_roots hn).mpr (by simp [IsRoot, eval_sub, h r])
  have bound : Fintype.card K ≤ (p - q).natDegree := by
    simpa using card_le_degree_of_subset_roots roots
  exact (not_lt_of_ge bound) ((natDegree_sub_le p q).trans_lt (max_lt hp hq))

/-- Compare low-degree polynomials by testing equality in every field row. -/
theorem MatrixTime.samePoly {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K C : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {z : ∀ i, Numbering (K i)} {c : ∀ i, Numbering (C i)}
    {P : ∀ i, C i → Polynomial (K i)}
    (h : MatrixTime x c z z (fun i j r => (P i j).eval r))
    (cols : SizeTime x c) (size : SizeTime x z)
    (lt : ∀ i j, (P i j).natDegree < Fintype.card (K i)) :
    TestTime x (fun i => (c i).prod (c i)) (fun i a => P i a.1 = P i a.2) := by
  refine TestTime.build _ (cols.prod cols) ?_
  intro J B _ y s a env ha
  have width := size.pull s env
  have left := ha.fst (cols.pull s env)
  have right := ha.snd (cols.pull s env)
  have test : TestTime y (fun j => z (s j))
      (fun j r => (P (s j) (a j).1).eval r = (P (s j) (a j).2).eval r) := by
    refine TestTime.build _ width ?_
    intro T E _ w u r env' hr
    have base := env'.trans (env.reindex u)
    have fieldSize := size.pull (s ∘ u) base
    have table := h.pull (s ∘ u) base
    exact (table.apply fieldSize fieldSize (left.pull u env') hr).eq
      (table.apply fieldSize fieldSize (right.pull u env') hr)
  refine (test.all width).congr (fun _ => rfl) ?_
  intro j
  apply congrArg (fun b => [b])
  rw [Bool.eq_iff_iff, truthBit_iff, truthBit_iff]
  exact ⟨eq_of_all_evals (lt _ _) (lt _ _), fun he r => congrArg (eval r) he⟩

/-- A nonzero fraction column uses a proper nonzero numerator over a monic cubic. -/
theorem fraction_spec {K F T Y : Type} [Field K] [Field F] [Algebra F K]
    [AddCommGroup Y] [Module F Y] (a b : K) (x : T → K) (ℓ : K →ₗ[F] Y)
    (j : FractionIndex a b) (hne : fractionColumn a b x ℓ j ≠ 0) :
    (fractionDen a b j).Monic ∧ Irreducible (fractionDen a b j) ∧
      (fractionDen a b j).natDegree = 3 ∧
      (fractionNumPoly a b j ≠ 0 ∧ (fractionNumPoly a b j).natDegree < 3) ∧
      ∀ t, (fractionDen a b j).eval (x t) ≠ 0 := by
  have num_ne : fractionNumPoly a b j ≠ 0 := by
    intro hz
    apply hne
    funext t
    simp [fractionColumn, hz]
  have num_degree : (fractionNumPoly a b j).natDegree < 3 :=
    ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le_of_le natDegree_X_le (natDegree_X_sub_C_le _))).trans_lt
        (by decide : 2 < 3)
  obtain ⟨j, k⟩ := j
  cases j with
  | inl t =>
      exact ⟨monic_Q _ _, t.property, natDegree_Q _ _, ⟨num_ne, num_degree⟩,
        fun r => irred_eval_ne t.property (x r)⟩
  | inr t =>
      exact ⟨monic_Q _ _, t.property, natDegree_Q _ _, ⟨num_ne, num_degree⟩,
        fun r => irred_eval_ne t.property (x r)⟩

#print axioms MatrixTime.samePoly
#print axioms fraction_spec

end Andreev.Bit
