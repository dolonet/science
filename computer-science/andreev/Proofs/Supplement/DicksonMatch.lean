import DicksonPair
import DicksonGamma

namespace Andreev.Dickson

/-- Distinct inputs in one Dickson fiber lift to the selected Frobenius group. -/
theorem Mode.match_pair {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
    {tw : Bool} (mode : Mode (Fintype.card K) (Fintype.card E) tw) (e : K →+* E)
    {x y : K} (ne : x ≠ y) (eq : D x = D y) :
    ∃ v : Eˣ, Act (Fintype.card K) tw v ∧ J v = e x := by
  obtain ⟨w, hw, hwne, hwinv, hwa⟩ := mode.primitive Fintype.one_lt_card
  have heq : D (e x) = D (e y) := by rw [← D_map, ← D_map, eq]
  obtain ⟨v, hv, hwv⟩ := pair hw hwne (fun h => ne (e.injective h)) heq
  obtain ⟨σ, hσ, fix, _⟩ := Andreev.PowerDescent.exists_cardFrobenius e
  -- Each trace in the base field forces Frobenius to preserve its inverse pair.
  have lift {u : Eˣ} {z : K} (hz : J u = e z) :
      u ^ Fintype.card K = u ∨ u ^ Fintype.card K = u⁻¹ := by
    apply J_eq.mp
    have h : σ (J u) = J u := by
      rw [hz]
      exact DFunLike.congr_fun fix z
    rw [J, map_add, hσ, hσ] at h
    simpa only [J, ← inv_pow, Units.val_pow_eq_pow_val] using h
  refine ⟨v, ?_, hv⟩
  have hvpow := lift hv
  have hwvpow := lift hwv
  rw [mul_pow, mul_inv_rev, mul_comm v⁻¹ w⁻¹] at hwvpow
  -- A mismatch forces either w or v to be self-inverse.
  cases tw
  · simp only [Act, Bool.false_eq_true, if_false] at hwa ⊢
    rcases hvpow with h | h
    · exact h
    · rw [hwa, h] at hwvpow
      rcases hwvpow with hp | hp
      · exact h.trans (mul_left_cancel hp)
      · exact (hwinv (mul_right_cancel hp)).elim
  · simp only [Act, if_true] at hwa ⊢
    rcases hvpow with h | h
    · rw [hwa, h] at hwvpow
      rcases hwvpow with hp | hp
      · exact (hwinv (mul_right_cancel hp).symm).elim
      · exact h.trans (mul_left_cancel hp)
    · exact h

#print axioms Andreev.Dickson.Mode.match_pair

end Andreev.Dickson
