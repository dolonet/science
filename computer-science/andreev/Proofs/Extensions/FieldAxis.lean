import OddAxis

namespace Andreev.OddPack

theorem axis_of_outside {F : Type} [Field F] {p T : ℕ} [Fact p.Prime] [CharP F p]
    (θ : F) (outside : θ ∉ Set.range (ZMod.castHom (show p ∣ p from dvd_refl _) F)) :
    Axis T θ := by
  let ι := ZMod.castHom (dvd_refl p) F
  refine Or.inr ?_
  intro a b eq
  have hb : (b : F) = 0 := by
    by_contra hb
    apply outside
    refine ⟨-(a : ZMod p) / (b : ZMod p), ?_⟩
    change ι (-(a : ZMod p) / (b : ZMod p)) = θ
    rw [map_div₀, map_neg, map_intCast, map_intCast, div_eq_iff hb]
    exact (eq_neg_of_add_eq_zero_right eq).symm
  exact ⟨by simpa [hb] using eq, hb⟩

theorem field_axis {F : Type} [Field F] [Fintype F] {p T : ℕ} [Fact p.Prime] [CharP F p]
    (enough : T = 1 ∨ p < Fintype.card F) : ∃ θ : F, Axis T θ := by
  rcases enough with hT | hp
  · exact ⟨0, Or.inl ⟨hT, rfl⟩⟩
  let ι := ZMod.castHom (dvd_refl p) F
  have hn : ¬ Function.Surjective ι := by
    intro hs
    have hc := Fintype.card_le_of_surjective ι hs
    rw [ZMod.card] at hc
    exact (not_le_of_gt hp) hc
  obtain ⟨θ, hθ⟩ := not_forall.mp hn
  exact ⟨θ, axis_of_outside θ hθ⟩

#print axioms Andreev.OddPack.axis_of_outside
#print axioms Andreev.OddPack.field_axis

end Andreev.OddPack
