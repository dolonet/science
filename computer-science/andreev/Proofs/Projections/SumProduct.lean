import FormulaRename

namespace Andreev.VNP

open DG285.HCVerifier
open scoped BigOperators Classical

variable {X I V R : Type} [Field R] {u : X → I → Bool} {s t : ℕ}
  {f g : X → MvPolynomial V R}

theorem HasSum.mul (h : HasSum u s f) (k : HasSum u t g) :
    HasSum u (s + t + 1) (fun x => f x * g x) := by
  obtain ⟨Z, hZ, p, a, hp, ha, hf⟩ := h
  obtain ⟨W, hW, q, b, hq, hb, hg⟩ := k
  -- Match the decision procedure used to enumerate assignments in HasSum.
  letI : DecidableEq (Z ⊕ W) := Classical.decEq _
  let left : I ⊕ Z → I ⊕ (Z ⊕ W) := Sum.map id Sum.inl
  let right : I ⊕ W → I ⊕ (Z ⊕ W) := Sum.map id Sum.inr
  refine ⟨Z ⊕ W, inferInstance, .and (renameBits left p) (renameBits right q),
    Sum.elim a b, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    simp only [Formula.gates, gates_rename]
    omega
  · intro i bit
    cases i with
    | inl z => exact ha z bit
    | inr w => exact hb w bit
  · intro x
    let aTerm : (Z → Bool) → MvPolynomial V R := fun z =>
      if p.eval (Sum.elim (u x) z) then ∏ i, a i (z i) else 0
    let bTerm : (W → Bool) → MvPolynomial V R := fun w =>
      if q.eval (Sum.elim (u x) w) then ∏ i, b i (w i) else 0
    change _ = f x * g x
    rw [← hf x, ← hg x]
    change _ = (∑ z, aTerm z) * (∑ w, bTerm w)
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun zw => aTerm zw.1 * bTerm zw.2)]
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Z W Bool)
    intro bits
    have hl : Sum.elim (u x) bits ∘ left = Sum.elim (u x) (bits ∘ Sum.inl) := by
      funext i
      cases i <;> rfl
    have hr : Sum.elim (u x) bits ∘ right = Sum.elim (u x) (bits ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    simp only [Formula.eval, eval_rename, hl, hr, Fintype.prod_sum_type]
    change (if p.eval (Sum.elim (u x) (bits ∘ Sum.inl)) &&
        q.eval (Sum.elim (u x) (bits ∘ Sum.inr)) then _ else _) =
      aTerm (bits ∘ Sum.inl) * bTerm (bits ∘ Sum.inr)
    cases hpl : p.eval (Sum.elim (u x) (bits ∘ Sum.inl)) <;>
      cases hql : q.eval (Sum.elim (u x) (bits ∘ Sum.inr)) <;>
      simp [aTerm, bTerm, hpl, hql]

theorem HasSum.one : HasSum u 1 (fun _ => (1 : MvPolynomial V R)) := by
  refine ⟨Empty, inferInstance, .const true, (fun i _ => Empty.elim i), ?_, ?_, ?_⟩
  · simp [Formula.gates]
  · intro i
    exact nomatch i
  · intro x
    simp [Formula.eval]

theorem HasSum.prod {A : Type} [Fintype A] {v : X → A → MvPolynomial V R}
    (h : ∀ a, HasSum u s (fun x => v x a)) :
    HasSum u (1 + Fintype.card A * (s + 1)) (fun x => ∏ a, v x a) := by
  have accum (S : Finset A) :
      HasSum u (1 + S.card * (s + 1)) (fun x => ∏ a ∈ S, v x a) := by
    induction S using Finset.induction_on with
    | empty => simpa using (HasSum.one (u := u) (V := V) (R := R))
    | @insert a S ha ih =>
        simp only [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha, Nat.add_mul]
        exact ((h a).mul ih).mono (by omega)
  simpa using accum Finset.univ

#print axioms Andreev.VNP.HasSum.mul
#print axioms Andreev.VNP.HasSum.one
#print axioms Andreev.VNP.HasSum.prod

end Andreev.VNP
