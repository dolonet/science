import LocalOffset
import SpillRead

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls Andreev.Two.Affine

theorem offset_reach {F : Type} [Field F] [Algebra Bit F] [CharP F 2] {m d r : ℕ}
    (e : BitFrame F m) (s : Tags d r) (room : d+r+1+3 < m)
    {u v : Place d} (adj : Adjacent u v) :
    let x := placeMap e s (by omega)
    (∃ j, (slide (localOffset e d r j)).act (some (x u)) = some (x v)) ∨
      ∃ c, e.alpha⁻¹ * spillOffset e d r c - e.alpha⁻¹ * x u = x v := by
  let x := placeMap e s (by omega)
  rcases adj with ⟨time,ne,near⟩ | ⟨time,role,step⟩
  · have diff : x u ≠ x v := x.injective.ne ne
    obtain ⟨j,h⟩ := local_offset e s u v time near diff
    change x v = _ - x u at h
    exact Or.inl ⟨j,(slide_act _ _ (h ▸ diff.symm)).trans (congrArg some h.symm)⟩
  · obtain ⟨c,h⟩ := spill_read e s u v time role step
    change x u + e.alpha * x v = _ at h
    refine Or.inr ⟨c,?_⟩
    change e.alpha⁻¹ * _ - e.alpha⁻¹ * x u = x v
    rw [← h,mul_add,inv_mul_cancel_left₀ (e.alpha_ne_zero (by omega)),add_sub_cancel_left]

#print axioms offset_reach

end Andreev.Direct
