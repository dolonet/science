import PlaceDigits
import PlaceMarker

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls Andreev.Two.Affine

variable {F : Type} [Field F] [Algebra Bit F] {m d r : ℕ}

noncomputable def placeMap (e : BitFrame F m) (s : Tags d r) (room : d+r+1 < m) :
    Place d ↪ F where
  toFun := siteCode e s
  inj' := by
    rintro ⟨i,x,b⟩ ⟨j,y,c⟩ eq
    obtain ⟨same,time,role⟩ := place_digits e room
      (v := rotated d i.val x.val) (w := rotated d j.val y.val)
      (s := s.tag i) (t := s.tag j) (a := b) (b := c) eq
    have ij := s.tag.injective time
    subst j c
    have xy : x = y := rotated_injective i.val same
    subst y
    rfl

theorem place_separate (e : BitFrame F m) (s : Tags d r) (room : d+r+1+3 < m) :
    Separate (placeMap e s (by omega)) e.alpha⁻¹ := by
  intro i j ij hj u v eq
  have hn := e.alpha_ne_zero (by omega)
  have reduce (k : ℕ) (hk : k ≤ 3) (z : F) :
      e.alpha^3 * (e.alpha⁻¹^k * z) = e.alpha^(3-k) * z := by
    rw [← mul_assoc,inv_pow,pow_sub₀ _ hn hk]
  have h := congrArg (fun z => e.alpha^3 * z) eq
  dsimp only at h
  rw [reduce i (by omega), reduce j hj] at h
  exact place_marker e room (3-j) (3-i) (by omega) (by omega)
    (physical v) (physical u) (s.tag v.1) (s.tag u.1) v.2.2 u.2.2 h.symm

#print axioms placeMap
#print axioms place_separate

end Andreev.Direct
