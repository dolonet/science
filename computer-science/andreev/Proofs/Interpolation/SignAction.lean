import PowerRecovery

namespace Andreev.Signs

open Andreev.PowerTest

/-- The recovered unit has the same Frobenius action as the anchor. -/
theorem sign_action {E : Type} [Field E] (σ : E →+* E) (q : ℕ)
    (pow : ∀ a : E, σ a = a ^ q) (g v u : Eˣ) (same : SameAction q g v)
    (w z b : E) (hw : σ w = w) (hz : σ z = z) (hb : σ b = b)
    (first : (u : E) = (z + b * ((v : E) - ↑(v⁻¹ : Eˣ))) / (2 * w))
    (second : ↑(u⁻¹ : Eˣ) = (z - b * ((v : E) - ↑(v⁻¹ : Eˣ))) / (2 * w)) :
    SameAction q g u := by
  have mapped : σ (u : E) =
      (z + b * (σ (v : E) - σ (↑(v⁻¹ : Eˣ) : E))) / (2 * w) := by
    conv_lhs => rw [first]
    simp only [map_div₀, map_add, map_sub, map_mul, map_ofNat, hw, hz, hb]
  rcases same with ⟨hg, hv⟩ | ⟨hg, hv⟩
  · have fixed : σ (v : E) = (v : E) := (pow _).trans hv
    have inverse : σ (↑(v⁻¹ : Eˣ) : E) = ↑(v⁻¹ : Eˣ) := by
      rw [map_units_inv, fixed, Units.val_inv_eq_inv_val]
    exact Or.inl ⟨hg, (pow _).symm.trans (by rwa [fixed, inverse, ← first] at mapped)⟩
  · have swapped : σ (v : E) = ↑(v⁻¹ : Eˣ) := (pow _).trans hv
    have inverse : σ (↑(v⁻¹ : Eˣ) : E) = (v : E) := by
      rw [map_units_inv, swapped, Units.val_inv_eq_inv_val, inv_inv]
    refine Or.inr ⟨hg, ?_⟩
    rw [← pow, mapped, swapped, inverse, second]
    congr 1
    ring

end Andreev.Signs

#print axioms Andreev.Signs.sign_action
