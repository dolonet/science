import SampleFieldData

namespace Andreev.SampleField

open Andreev.Dickson

private theorem image_eq :
    (Finset.univ.erase (0 : F)).image (fun x => x + x⁻¹) = good := by decide

/-- The displayed sixteen values are the union of the two comparison lists. -/
theorem good_eq (χ : Fˣ →* Multiplicative (ZMod 3)) :
    good = rows (RingHom.id F) false χ false ∪ rows (RingHom.id F) false χ true := by
  ext z
  rw [← image_eq, Finset.mem_image, Finset.mem_union, mem_rows, mem_rows]
  constructor
  · rintro ⟨x,hx,rfl⟩
    let u : Fˣ := Units.mk0 x (Finset.mem_erase.mp hx).1
    have hu : Act (Fintype.card F) false u := by
      change u ^ Fintype.card F = u
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,FiniteField.pow_card]
    have hj : J u = x + x⁻¹ := by simp [J,u]
    by_cases h : χ u = 1
    · exact .inl ⟨u,hu,by simp [h],hj⟩
    · exact .inr ⟨u,hu,by simp [h],hj⟩
  · rintro (⟨u,_,_,h⟩|⟨u,_,_,h⟩) <;>
      exact ⟨u,Finset.mem_erase.mpr ⟨u.ne_zero,Finset.mem_univ _⟩,by rw [← Units.val_inv_eq_inv_val]; exact h⟩

#print axioms Andreev.SampleField.good_eq

end Andreev.SampleField
