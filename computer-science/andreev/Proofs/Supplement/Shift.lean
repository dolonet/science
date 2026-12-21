import Andreev.Projection

/-! The nonzero variant of the decision and counting corollary. -/
namespace DG29.Shift

open Polynomial Andreev.Projection

variable {K : Type*} [Field K] [DecidableEq K]

/-- Fitting polynomials for a full table at a fixed degree cap. -/
abbrev Fitting (S : K → Finset K) (k : ℕ) :=
  {f : BoundedPolynomial K k // ∀ x, f.val.eval x ∈ S x}

/-- Translate each row by the negative evaluation of the distinguished polynomial. -/
def shiftedLists (S : K → Finset K) (f₀ : K[X]) (x : K) : Finset K :=
  (S x).image (fun y => y - f₀.eval x)

theorem mem_shiftedLists (S : K → Finset K) (f₀ : K[X]) (x y : K) :
    y ∈ shiftedLists S f₀ x ↔ y + f₀.eval x ∈ S x := by
  rw [shiftedLists, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [sub_add_cancel]
  · intro hy
    exact ⟨_, hy, add_sub_cancel_right _ _⟩

theorem zero_mem_shiftedLists {S : K → Finset K} {k : ℕ} (f₀ : Fitting S k) (x : K) :
    0 ∈ shiftedLists S f₀.val.val x := by
  rw [mem_shiftedLists, zero_add]
  exact f₀.property x

/-- Subtraction and addition of the distinguished polynomial are inverse on fitting sets. -/
noncomputable def fittingTranslation {S : K → Finset K} {k : ℕ} (f₀ : Fitting S k) :
    Fitting S k ≃ Fitting (shiftedLists S f₀.val.val) k where
  toFun f := ⟨⟨f.val.val - f₀.val.val,
    (natDegree_sub_le _ _).trans (max_le f.val.property f₀.val.property)⟩, by
      intro x
      rw [mem_shiftedLists, eval_sub, sub_add_cancel]
      exact f.property x⟩
  invFun g := ⟨⟨g.val.val + f₀.val.val,
    (natDegree_add_le _ _).trans (max_le g.val.property f₀.val.property)⟩, by
      intro x
      rw [eval_add, ← mem_shiftedLists]
      exact g.property x⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    exact sub_add_cancel _ _
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel_right _ _

/-- The extra accepting witness translates to the zero polynomial. -/
noncomputable def shiftedZero {S : K → Finset K} {k : ℕ} (f₀ : Fitting S k) :
    Fitting (shiftedLists S f₀.val.val) k :=
  ⟨⟨0, by simp⟩, by simpa only [eval_zero] using zero_mem_shiftedLists f₀⟩

theorem fittingTranslation_zero {S : K → Finset K} {k : ℕ} (f₀ : Fitting S k) :
    fittingTranslation f₀ f₀ = shiftedZero f₀ := by
  apply Subtype.ext
  apply Subtype.ext
  exact sub_self _

/-- Removing the distinguished witness gives an exact nonzero correspondence. -/
noncomputable def nonzeroFittingEquiv {S : K → Finset K} {k : ℕ} {W : Type*}
    (f₀ : Fitting S k) (e : Fitting S k ≃ Option W) (he : e f₀ = none) :
    {g : Fitting (shiftedLists S f₀.val.val) k // g.val.val ≠ 0} ≃ W := by
  classical
  let Z := shiftedZero f₀
  let E := e.symm.trans (fittingTranslation f₀)
  have hE : E none = Z := by
    change fittingTranslation f₀ (e.symm none) = shiftedZero f₀
    rw [← he, e.symm_apply_apply, fittingTranslation_zero]
  let e₁ := (Equiv.optionSubtype Z) ⟨E, hE⟩
  let e₂ := Equiv.subtypeEquiv
    (Equiv.refl (Fitting (shiftedLists S f₀.val.val) k))
    (p := fun g => g.val.val ≠ 0) (q := fun g => g ≠ Z) (by
      intro g
      apply not_congr
      constructor
      · intro hg
        apply Subtype.ext
        apply Subtype.ext
        exact hg
      · intro hg
        exact congrArg (fun p : Fitting (shiftedLists S f₀.val.val) k => p.val.val) hg)
  exact e₂.trans e₁.symm

/-- The nonzero polynomial for a witness is its original polynomial minus the extra one. -/
theorem nonzeroFittingEquiv_symm_value {S : K → Finset K} {k : ℕ} {W : Type*}
    (f₀ : Fitting S k) (e : Fitting S k ≃ Option W) (he : e f₀ = none) (w : W) :
    ((nonzeroFittingEquiv f₀ e he).symm w).val.val.val = (e.symm (some w)).val.val - f₀.val.val :=
  rfl

/-- A false tag accepts only the all-zero input. A true tag runs the verifier. -/
def taggedAccept {n : ℕ} (C : (Fin n → Bool) → Bool) (b : Bool) (w : Fin n → Bool) : Bool :=
  ((!b) && decide (w = fun _ => false)) || (b && C w)

/-- The extra all-zero tagged input corresponds to `none`. -/
def taggedWitnessEquiv {n : ℕ} (C : (Fin n → Bool) → Bool) :
    {bw : Bool × (Fin n → Bool) // taggedAccept C bw.1 bw.2 = true} ≃
      Option {w : Fin n → Bool // C w = true} where
  toFun := fun ⟨⟨b, w⟩, hw⟩ =>
    match b with
    | false => none
    | true => some ⟨w, by simpa [taggedAccept] using hw⟩
  invFun := fun o =>
    match o with
    | none => ⟨⟨false, fun _ => false⟩, by simp [taggedAccept]⟩
    | some w => ⟨⟨true, w.val⟩, by simpa [taggedAccept] using w.property⟩
  left_inv := by
    rintro ⟨⟨b, w⟩, hw⟩
    cases b
    · have h : w = fun _ => false := by simpa [taggedAccept] using hw
      subst w
      rfl
    · rfl
  right_inv := by
    intro o
    cases o <;> rfl

theorem taggedWitnessEquiv_zero {n : ℕ} (C : (Fin n → Bool) → Bool) :
    taggedWitnessEquiv C ⟨⟨false, fun _ => false⟩, by simp [taggedAccept]⟩ = none := rfl

#print axioms zero_mem_shiftedLists
#print axioms fittingTranslation_zero
#print axioms nonzeroFittingEquiv
#print axioms nonzeroFittingEquiv_symm_value
#print axioms taggedWitnessEquiv
#print axioms taggedWitnessEquiv_zero

end DG29.Shift
