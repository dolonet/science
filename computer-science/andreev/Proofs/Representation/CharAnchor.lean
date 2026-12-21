import CharData

namespace Andreev.Bit

open Multiplicative

variable {E : Type} [Field E] {χ : Eˣ →* Multiplicative (ZMod 3)}

private theorem charValue_unit (u : Eˣ) : charValue χ (u : E) = toAdd (χ u) := by
  rw [charValue, dif_neg u.ne_zero]
  congr 2
  exact Units.ext rfl

theorem split_anchor_exists {v : E} (hv : charValue χ v = 1)
    (b : ZMod 3) (hb : b ≠ 0) : ∃ a : E, a ≠ 0 ∧ charValue χ a = b := by
  have hv0 : v ≠ 0 := by
    intro h
    subst v
    rw [charValue, dif_pos rfl] at hv
    exact zero_ne_one hv
  let u := Units.mk0 v hv0
  have hu : toAdd (χ u) = 1 := (charValue_unit u).symm.trans hv
  have cases : ∀ j : ZMod 3, j ≠ 0 → j = 1 ∨ j = -1 := by decide
  rcases cases b hb with rfl | rfl
  · exact ⟨v, hv0, hv⟩
  · refine ⟨(u⁻¹ : Eˣ), (u⁻¹).ne_zero, ?_⟩
    rw [charValue_unit, map_inv, toAdd_inv, hu]

private theorem anchor_square_sub_one (q : ℕ) :
    q ^ 2 - 1 = (q - 1) * (q + 1) := by
  rw [Nat.mul_sub_right_distrib, one_mul, Nat.mul_add, mul_one, pow_two]
  omega

theorem nonsplit_anchor_exists [Fintype E] {v : E} (hv : charValue χ v = 1)
    (b : ZMod 3) (hb : b ≠ 0) {q : ℕ} (hE : Fintype.card E = q ^ 2)
    (hq : q % 3 = 2) : ∃ a : E, a ≠ 0 ∧ charValue χ a = b ∧ a ^ q = a⁻¹ := by
  classical
  obtain ⟨x, hx0, hx⟩ := split_anchor_exists hv b hb
  let u := Units.mk0 x hx0
  have hu : toAdd (χ u) = b := (charValue_unit u).symm.trans hx
  have hcast : ((q - 1 : ℕ) : ZMod 3) = 1 := by
    have h : q - 1 = 3 * (q / 3) + 1 := by omega
    rw [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  let a := u ^ (q - 1)
  have hrel : a ^ q = a⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    change (u ^ (q - 1)) ^ q * u ^ (q - 1) = 1
    rw [← pow_succ, ← pow_mul, ← anchor_square_sub_one, ← hE, ← Fintype.card_units]
    exact pow_card_eq_one
  refine ⟨(a : E), a.ne_zero, ?_, ?_⟩
  · rw [charValue_unit]
    change toAdd (χ (u ^ (q - 1))) = b
    rw [map_pow, toAdd_pow, nsmul_eq_mul, hcast, one_mul, hu]
  · simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] using
      congrArg (fun w : Eˣ => (w : E)) hrel

theorem anchor_ne_inv {g : Eˣ} (hg : toAdd (χ g) ≠ 0) : g ≠ g⁻¹ := by
  intro h
  have he : toAdd (χ g) = toAdd (χ g⁻¹) :=
    congrArg (fun w : Eˣ => toAdd (χ w)) h
  rw [map_inv, toAdd_inv] at he
  have fixed_zero : ∀ j : ZMod 3, j = -j → j = 0 := by decide
  exact hg (fixed_zero _ he)

#print axioms split_anchor_exists
#print axioms nonsplit_anchor_exists
#print axioms anchor_ne_inv

end Andreev.Bit
