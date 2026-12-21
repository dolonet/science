import SignedRecoveryFactors

/-! # Ternary exponents of roots ordered by their value at the anchor -/

namespace DG285.SignedRecovery

open Polynomial
open scoped BigOperators

variable {E J : Type*} [Field E] [Fintype J]

private theorem cancel_scale (g : Eˣ) (p : E[X]) :
    C (g : E) * (C (↑(g⁻¹) : E) * p) = p := by
  simp [← mul_assoc, ← C_mul, ← Units.val_mul]

/-- Divide the first root by its anchor value and scale the second root
reciprocally. Their product stays fixed and their trace changes. -/
private noncomputable def anchorScale {W Z : E[X]} (g : Eˣ) (r : Sign.Roots W Z) :
    Sign.Roots W (C (↑(g⁻¹) : E) * r.first + C (g : E) * r.second) where
  first := C (↑(g⁻¹) : E) * r.first
  second := C (g : E) * r.second
  sum_eq := rfl
  prod_eq := by
    rw [mul_mul_mul_comm, ← C_mul, ← Units.val_mul]
    simpa using r.prod_eq

/-- At the anchor, the two values determine the scalar factors. The
multiplicities in the first root determine the unique ternary digits. -/
theorem anchored_root_exponents (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hne : ∀ i j, i ≠ j → ¬ Associated (H i) (H j))
    (e : E) (hone : ∀ j, (H j).eval e = 1) (g : Eˣ)
    {Z : E[X]} (r : Sign.Roots (∏ j, H j) Z) (hr : r.first.eval e = (g : E)) :
    ∃! c : J → Fin 3,
      r.first = C (g : E) * ∏ j, H j ^ (c j).val ∧
        r.second = C (↑(g⁻¹) : E) * ∏ j, H j ^ (2 - (c j).val) := by
  have he : (anchorScale g r).first.eval e = 1 := by
    change (C (↑(g⁻¹) : E) * r.first).eval e = 1
    rw [eval_mul, eval_C, hr, ← Units.val_mul]
    simp
  obtain ⟨c, ⟨hc₁, hc₂⟩, huniq⟩ := root_exponents H hH
    (normalize_injective_of_nonassociated H hne) e hone (anchorScale g r) he
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · rw [← hc₁]
    exact (cancel_scale g r.first).symm
  · rw [← hc₂]
    simpa [anchorScale] using (cancel_scale g⁻¹ r.second).symm
  · intro b hb
    apply huniq b
    constructor
    · change C (↑(g⁻¹) : E) * r.first = _
      rw [hb.1]
      simpa using cancel_scale g⁻¹ (∏ j, H j ^ (b j).val)
    · change C (g : E) * r.second = _
      rw [hb.2, cancel_scale]

/-- Scaling by reciprocal conjugate scalars preserves the exchange of the
roots and gives complementary exponents at conjugate factors. -/
theorem anchored_conjugate_exponents (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hne : ∀ i j, i ≠ j → ¬ Associated (H i) (H j))
    (σ : E →+* E) (τ : J ≃ J) (hconj : ∀ j, (H j).map σ = H (τ j))
    (g : Eˣ) (hg : σ (g : E) = (↑(g⁻¹) : E))
    {Z : E[X]} (r : Sign.Roots (∏ j, H j) Z) (hmap : r.first.map σ = r.second)
    (c : J → Fin 3) (hc : r.first = C (g : E) * ∏ j, H j ^ (c j).val) :
    ∀ j, (c j).val + (c (τ.symm j)).val = 2 := by
  refine conjugate_exponents H hH (normalize_injective_of_nonassociated H hne)
    σ τ hconj (anchorScale g r) ?_ c ?_
  · have hi : σ (↑(g⁻¹) : E) = (g : E) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hg, Units.val_inv_eq_inv_val, inv_inv]
    simp only [anchorScale, Polynomial.map_mul, map_C, hi, hmap]
  · change C (↑(g⁻¹) : E) * r.first = _
    rw [hc]
    simpa using cancel_scale g⁻¹ (∏ j, H j ^ (c j).val)

end DG285.SignedRecovery

namespace DG285.Sign.Roots

open Polynomial

variable {E : Type*} [Field E]

/-- A coefficient map fixing the quadratic and the anchor swaps its roots
when it moves the first root's anchor value to a distinct inverse. -/
theorem conjugate_swap_of_anchor {W Z : E[X]} (r : Roots W Z)
    (σ : E →+* E) (hW : W.map σ = W) (hZ : Z.map σ = Z)
    (e : E) (he : σ e = e) (g : Eˣ) (hr : r.first.eval e = (g : E))
    (hg : σ (g : E) = (↑(g⁻¹) : E)) (hneq : g ≠ g⁻¹) :
    r.first.map σ = r.second ∧ r.second.map σ = r.first := by
  let s : Roots W Z :=
    { first := r.first.map σ
      second := r.second.map σ
      sum_eq := by rw [← Polynomial.map_add, r.sum_eq, hZ]
      prod_eq := by rw [← Polynomial.map_mul, r.prod_eq, Polynomial.map_pow, hW] }
  rcases r.eq_or_swap s with h | h
  · have hf : r.first.map σ = r.first := congrArg Roots.first h
    have hm : (r.first.map σ).eval e = (↑(g⁻¹) : E) := by
      rw [← he, eval_map, eval₂_hom, hr, hg]
    rw [hf, hr] at hm
    exact (hneq (Units.ext hm)).elim
  · exact ⟨congrArg Roots.first h, congrArg Roots.second h⟩

end DG285.Sign.Roots

#print axioms DG285.SignedRecovery.anchored_root_exponents
#print axioms DG285.SignedRecovery.anchored_conjugate_exponents
#print axioms DG285.Sign.Roots.conjugate_swap_of_anchor
