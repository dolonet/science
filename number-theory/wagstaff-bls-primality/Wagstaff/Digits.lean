module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ModEq

namespace Wagstaff

/-- The middle digit is odd even before primality is established. -/
public theorem middle_odd {N F c₁ c₂ : ℕ} (hN : N % 4 = 3) (even : Even F)
    (digits : N = c₂ * F ^ 2 + c₁ * F + 1) : Odd c₁ := by
  rw [← Nat.not_even_iff_odd]
  intro he
  obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp even
  obtain ⟨v, hv⟩ := even_iff_exists_two_mul.mp he
  have : N = 4 * (c₂*u^2 + v*u) + 1 := by rw [digits, hu, hv]; ring
  omega

/-- Write the discriminant without truncated subtraction. With both
digits odd its residue is 5 modulo 8, so it cannot be a square. -/
public theorem odd_digits_nonsquare {c₁ c₂ : ℕ} (h₁ : Odd c₁) (h₂ : Odd c₂) :
    c₁ ^ 2 ≡ 5 + 4*c₂ [MOD 8] ∧ ∀ z : ℕ, c₁ ^ 2 ≠ z ^ 2 + 4*c₂ := by
  have oddSq : ∀ a : Fin 8, a.val % 2 = 1 → a.val ^ 2 % 8 = 1 := by decide
  have noSq : ∀ a : Fin 8, a.val ^ 2 % 8 ≠ 5 := by decide
  rw [Nat.odd_iff] at h₁ h₂
  have hs : c₁ ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    exact oddSq ⟨c₁ % 8, Nat.mod_lt _ (by decide)⟩ (by change c₁ % 8 % 2 = 1; omega)
  constructor
  · unfold Nat.ModEq
    omega
  · intro z hz
    have bad : z ^ 2 % 8 = 5 := by omega
    rw [Nat.pow_mod] at bad
    exact noSq ⟨z % 8, Nat.mod_lt _ (by decide)⟩ bad

end Wagstaff
