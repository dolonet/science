import CharData

namespace Andreev.Bit

open Multiplicative

variable {E : Type} [Field E] {χ : Eˣ →* Multiplicative (ZMod 3)}

theorem charValue_unit (χ : Eˣ →* Multiplicative (ZMod 3)) (w : Eˣ) :
    charValue χ (w : E) = toAdd (χ w) := by
  simp [charValue, Units.ne_zero]

private theorem cube_zero : Cube (0 : E) :=
  ⟨0, by simp⟩

private theorem unit_cube_iff (w : Eˣ) :
    Cube (w : E) ↔ ∃ v : Eˣ, w = v ^ 3 := by
  constructor
  · rintro ⟨v, hv⟩
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hv
      exact w.ne_zero hv
    refine ⟨Units.mk0 v hv0, Units.ext ?_⟩
    simpa using hv
  · rintro ⟨v, rfl⟩
    exact ⟨(v : E), by simp⟩

private theorem charValue_unit_zero_iff (hχ : CubicKernel χ) (w : Eˣ) :
    charValue χ (w : E) = 0 ↔ Cube (w : E) := by
  rw [charValue_unit, unit_cube_iff, ← hχ w]
  exact ⟨fun h => toAdd.injective h, fun h => congrArg toAdd h⟩

private theorem zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have h : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  exact h x

theorem noncube_exists [Fintype E] (hdiv : 3 ∣ Fintype.card E - 1) :
    ∃ v : E, ¬ Cube v := by
  obtain ⟨χ, hχ, hsurj⟩ := Andreev.PowerTest.exists_cubic_character hdiv
  obtain ⟨w, hw⟩ := hsurj 1
  change toAdd (χ w) = 1 at hw
  refine ⟨(w : E), fun h => ?_⟩
  have hz := (charValue_unit_zero_iff hχ w).mpr h
  rw [charValue_unit, hw] at hz
  exact (by decide : (1 : ZMod 3) ≠ 0) hz

theorem normalize_cubic [Fintype E] (hdiv : 3 ∣ Fintype.card E - 1) (v : E)
    (hv : ¬ Cube v) :
    ∃ χ : Eˣ →* Multiplicative (ZMod 3), CubicKernel χ ∧ charValue χ v = 1 := by
  obtain ⟨χ, hχ, _⟩ := Andreev.PowerTest.exists_cubic_character hdiv
  have hv0 : v ≠ 0 := fun h => hv (h ▸ cube_zero)
  let w := Units.mk0 v hv0
  have h0 : charValue χ v ≠ 0 := fun h => hv ((charValue_unit_zero_iff hχ w).mp h)
  rcases zmod_three_cases (charValue χ v) with h | h | h
  · exact (h0 h).elim
  · exact ⟨χ, hχ, h⟩
  · let ψ := invMonoidHom.comp χ
    refine ⟨ψ, ?_, ?_⟩
    · intro u
      change (χ u)⁻¹ = 1 ↔ ∃ t : Eˣ, u = t ^ 3
      simpa using hχ u
    · have hψ : charValue ψ v = -charValue χ v := by
        change charValue ψ (w : E) = -charValue χ (w : E)
        rw [charValue_unit, charValue_unit]
        rfl
      rw [hψ, h]
      decide

theorem charValue_formula (hχ : CubicKernel χ) {v : E} (hv : charValue χ v = 1)
    (a : E) [Decidable (Cube a)] [Decidable (Cube (a / v))] :
    charValue χ a = if Cube a then 0 else if Cube (a / v) then 1 else 2 := by
  classical
  by_cases ha0 : a = 0
  · subst a
    simp [charValue, cube_zero]
  have hv0 : v ≠ 0 := by
    intro h
    subst v
    simp [charValue] at hv
  let u := Units.mk0 a ha0
  let w := Units.mk0 v hv0
  have h0 : charValue χ a = 0 ↔ Cube a := charValue_unit_zero_iff hχ u
  have huv : ((u / w : Eˣ) : E) = a / v := by
    simp [u, w]
  have hdiff : charValue χ (a / v) = charValue χ a - 1 := by
    have hvw : charValue χ (w : E) = 1 := hv
    rw [← hvw, ← huv]
    change charValue χ ((u / w : Eˣ) : E) = charValue χ (u : E) - charValue χ (w : E)
    rw [charValue_unit χ (u / w), charValue_unit χ u, charValue_unit χ w,
      map_div, toAdd_div]
  have h1 : charValue χ a = 1 ↔ Cube (a / v) := by
    have hc := charValue_unit_zero_iff hχ (u / w)
    rwa [huv, hdiff, sub_eq_zero] at hc
  by_cases ha : Cube a
  · rw [if_pos ha, h0.mpr ha]
  by_cases hab : Cube (a / v)
  · rw [if_neg ha, if_pos hab, h1.mpr hab]
  rw [if_neg ha, if_neg hab]
  rcases zmod_three_cases (charValue χ a) with h | h | h
  · exact (ha (h0.mp h)).elim
  · exact (hab (h1.mp h)).elim
  · exact h

#print axioms charValue_unit
#print axioms noncube_exists
#print axioms normalize_cubic
#print axioms charValue_formula

end Andreev.Bit
