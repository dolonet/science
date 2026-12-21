import SignAction
import SignUnit

namespace Andreev.Signs

open Andreev.PowerTest Andreev.PowerDescent

/-- A trace witness can be moved to another row with the same square class
of the discriminant. A zero discriminant at the target is allowed. -/
theorem sign_lift {K E : Type} [Field K] [Field E] [Fintype K] (ι : K →+* E)
    (two : (2 : E) ≠ 0) (g v : Eˣ) (same : SameAction (Fintype.card K) g v)
    (w z a b r : K) (hw : w ≠ 0)
    (source : ι b = ι a * ((v : E) + ↑(v⁻¹ : Eˣ)))
    (ratio : z^2 - 4*w^2 = r^2 * (b^2 - 4*a^2)) :
    ∃ u : Eˣ, SameAction (Fintype.card K) g u ∧
      ι z = ι w * ((u : E) + ↑(u⁻¹ : Eˣ)) := by
  obtain ⟨σ,pow,fix,_⟩ := exists_cardFrobenius ι
  have fixed (x : K) : σ (ι x) = ι x := DFunLike.congr_fun fix x
  have pair : (v : E) * ↑(v⁻¹ : Eˣ) = 1 := by simp
  let t := ι (r*a) * ((v : E) - ↑(v⁻¹ : Eˣ))
  have sq : t^2 = (ι z)^2 - 4*(ι w)^2 := by
    have e := congrArg ι ratio
    simp only [map_sub, map_pow, map_mul, map_ofNat, source] at e
    rw [e]
    dsimp only [t]
    rw [map_mul]
    generalize (v : E) = c, (↑(v⁻¹ : Eˣ) : E) = d at pair ⊢
    calc
      _ = (ι r)^2 * ((ι a * (c+d))^2 - 4*(ι a)^2*(c*d)) := by ring
      _ = _ := by rw [pair, mul_one]
  have hw' : ι w ≠ 0 := fun h => hw (ι.injective (h.trans (map_zero ι).symm))
  obtain ⟨u,first,second,hit⟩ := sign_unit (ι w) (ι z) t hw' two sq
  exact ⟨u, sign_action σ _ pow g v u same _ _ _ (fixed w) (fixed z)
    (fixed (r*a)) first second, hit⟩

#print axioms sign_lift

end Andreev.Signs
