import SumWires

namespace Andreev.VNP

open DG285.HCVerifier
open scoped Classical

variable {X Y I W V R : Type} [Field R] {u : X → I → Bool} {s t : ℕ}

def joinRead (u : X → I → Bool) (v : Y → W → Bool) (p : X × Y) : I ⊕ W → Bool :=
  Sum.elim (u p.1) (v p.2)

/-- A family of encoded choices can be summed by checking that the new bits form
a valid code and charging unit weights for those bits. -/
theorem HasSum.capture [Fintype W] [Fintype Y] {v : Y → W → Bool}
    (inj : Function.Injective v) (valid : Checks id t (Set.range v))
    {g : X × Y → MvPolynomial V R} (h : HasSum (joinRead u v) s g) :
    HasSum u (s + Fintype.card W + t + 1) (fun x => ∑ y, g (x,y)) := by
  obtain ⟨Z, hz, f, a, sz, ha, ef⟩ := h
  letI : DecidableEq (W ⊕ Z) := Classical.decEq _
  obtain ⟨b, sb, eb⟩ := valid
  let r : (I ⊕ W) ⊕ Z → I ⊕ (W ⊕ Z) := (Equiv.sumAssoc I W Z)
  let c : W ⊕ Z → Bool → MvPolynomial V R := Sum.elim (fun _ _ => 1) a
  refine ⟨W ⊕ Z, inferInstance, .and (renameBits r f) (renameBits (Sum.inr ∘ Sum.inl) b),
    c, ?_, ?_, fun x => ?_⟩
  · simp only [Fintype.card_sum, Formula.gates, gates_rename]
    omega
  · rintro (_|z) i
    · exact Atom.one
    · exact ha z i
  · let code (w : W → Bool) (z : Z → Bool) := Sum.elim w z
    let val (w : W → Bool) (z : Z → Bool) :=
      if Formula.eval (Sum.elim (Sum.elim (u x) w) z) f then ∏ i, a i (z i) else 0
    rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow W Z Bool).symm, Fintype.sum_prod_type]
    trans ∑ w : W → Bool, if w ∈ Set.range v then ∑ z, val w z else 0
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hw (z : Z → Bool) : Sum.elim (u x) (code w z) ∘ (Sum.inr ∘ Sum.inl) = w := rfl
      have hr (z : Z → Bool) : Sum.elim (u x) (code w z) ∘ r = Sum.elim (Sum.elim (u x) w) z := by
        funext q
        rcases q with (i|j)|i <;> rfl
      change (∑ z : Z → Bool, if Formula.eval (Sum.elim (u x) (code w z)) _
          then ∏ i, c i (code w z i) else 0) = _
      have htest (w : W → Bool) : b.eval w = true ↔ w ∈ Set.range v := eb w
      by_cases hw' : w ∈ Set.range v <;>
        simp only [Formula.eval, Bool.and_eq_true, eval_rename, hw, hr, htest, hw',
          and_true, and_false, if_true, if_false, Finset.sum_const_zero, Fintype.prod_sum_type]
      simp [c, code, val]
    · have he : Finset.univ.filter (fun w => w ∈ Set.range v) = Finset.univ.image v := by
        ext w; simp [Set.mem_range]
      rw [← Finset.sum_filter, he, Finset.sum_image (fun _ _ _ _ h => inj h)]
      exact Finset.sum_congr rfl fun y _ => ef (x,y)

#print axioms HasSum.capture

end Andreev.VNP
