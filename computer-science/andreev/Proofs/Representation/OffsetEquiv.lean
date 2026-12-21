import OffsetSpec

namespace Andreev.Bit

open Andreev.Projection Polynomial

variable {K : Type} [Field K] {q k : ℕ}

theorem offset_zero (e : Fin q ≃ K) (M : Fin (q*q) → Bool) (f : BoundedPolynomial K k)
    (hf : FitsMatrix e M f) :
    ∀ i, offsetMatrix e M f (finProdFinEquiv (i, e.symm 0)) = true := by
  intro i
  simpa only [offsetMatrix, Equiv.symm_apply_apply, Equiv.apply_symm_apply, zero_add]
    using hf i

/-- Adding the distinguished polynomial identifies the nonzero translated solutions with
the original solutions other than that polynomial. -/
noncomputable def offsetEquiv (e : Fin q ≃ K) (M : Fin (q*q) → Bool)
    (f : BoundedPolynomial K k) :
    {g : BoundedPolynomial K k // Eligible e (offsetMatrix e M f) true g} ≃
      {g : {g : BoundedPolynomial K k // FitsMatrix e M g} // g.val ≠ f} where
  toFun g := by
    let h : BoundedPolynomial K k := ⟨g.val.val + f.val,
      (natDegree_add_le _ _).trans (max_le g.val.property f.property)⟩
    refine ⟨⟨h, ?_⟩, ?_⟩
    · intro i
      simpa only [h, eval_add, offsetMatrix, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        using g.property.1 i
    · intro heq
      apply g.property.2 rfl
      have hp : g.val.val + f.val = f.val := congrArg Subtype.val heq
      exact add_right_cancel (hp.trans (zero_add f.val).symm)
  invFun g := by
    let h : BoundedPolynomial K k := ⟨g.val.val.val - f.val,
      (natDegree_sub_le _ _).trans (max_le g.val.val.property f.property)⟩
    refine ⟨h, ⟨?_, ?_⟩⟩
    · intro i
      simpa only [h, eval_sub, offsetMatrix, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        sub_add_cancel] using g.val.property i
    · intro _ hz
      apply g.property
      apply Subtype.ext
      exact sub_eq_zero.mp hz
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel_right _ _
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact sub_add_cancel _ _

#print axioms offset_zero
#print axioms offsetEquiv

end Andreev.Bit
