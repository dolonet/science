import DicksonGroup

namespace Andreev.Dickson

theorem Mode.cube {E : Type} [Field E] [Fintype E] {q : ℕ} {tw : Bool}
    (mode : Mode q (Fintype.card E) tw) (hq : 2 ≤ q) {u : Eˣ}
    (hu : Act q tw (u ^ 3)) : Act q tw u := by
  have hq' : 1 ≤ q := by omega
  rcases mode with ⟨rfl, _, hcard⟩ | ⟨rfl, hmod, hcard⟩
  · apply (act_iff hq').mpr
    apply Units.ext
    simpa only [order, Bool.false_eq_true, if_false, ← hcard,
      Units.val_pow_eq_pow_val, Units.val_one] using
      FiniteField.pow_card_sub_one_eq_one (u : E) u.ne_zero
  · apply (act_iff hq').mpr
    have hu' := (act_iff hq').mp hu
    change (u ^ 3) ^ (q + 1) = 1 at hu'
    change u ^ (q + 1) = 1
    have hcube : (u ^ (q + 1)) ^ 3 = 1 := by
      rwa [← pow_mul, Nat.mul_comm, pow_mul]
    have hfull : (u ^ (q + 1)) ^ (q - 1) = 1 := by
      apply Units.ext
      have hexp : (q + 1) * (q - 1) = q ^ 2 - 1 := by
        calc
          (q + 1) * (q - 1) = (q + 1) * q - (q + 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          _ = q ^ 2 - 1 := by
            rw [Nat.add_mul, Nat.one_mul, pow_two]
            omega
      rw [← pow_mul, hexp, ← hcard, Units.val_pow_eq_pow_val, Units.val_one]
      exact FiniteField.pow_card_sub_one_eq_one (u : E) u.ne_zero
    have hrem : q - 1 = 3 * (q / 3) + 1 := by omega
    rwa [hrem, pow_succ, pow_mul, hcube, one_pow, one_mul] at hfull

theorem Mode.cube_label {E : Type} [Field E] [Fintype E] {q : ℕ} {tw : Bool}
    (mode : Mode q (Fintype.card E) tw) (hq : 2 ≤ q)
    {χ : Eˣ →* Multiplicative (ZMod 3)} (ker : Kernel χ) {u : Eˣ}
    (hu : Act q tw u) : χ u = 1 ↔ ∃ v : Eˣ, Act q tw v ∧ u = v ^ 3 := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := (ker u).mp h
    exact ⟨v, mode.cube hq hu, rfl⟩
  · rintro ⟨v, _, h⟩
    exact (ker u).mpr ⟨v, h⟩

#print axioms Andreev.Dickson.Mode.cube
#print axioms Andreev.Dickson.Mode.cube_label

end Andreev.Dickson
