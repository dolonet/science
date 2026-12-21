import FieldOrders
import ExplicitOrder

namespace Andreev.Network

open DG285.Plane DG29.Presentation

/-- A polynomially bounded prime and one certificate per accepting input.
The range assumption concerns only the chosen degree function. -/
theorem prime_certificates {s n m : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (k : ℕ → ℕ) (B : ℕ) (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3) :
    ∃ p : ℕ, ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩;
      target B s ≤ p ∧ p ≤ 2 * target B s ∧ p ≤ 2 * ((B + 2^128)*s^5) ∧
      Certified (modulus p 1) (monic p 1) (k p) {b // c.accepted b} := by
  obtain ⟨hb,ha,hlog,hpoly⟩ := target_bounds B hs
  obtain ⟨p,hp,hl,hu⟩ := prime_order ha
  letI : Fact p.Prime := ⟨hp⟩
  have hh := hlog.trans (Nat.cast_le.mpr hl)
  obtain ⟨lo,up⟩ := hk p (hb.trans hl)
  exact ⟨p,hp,hl,hu,hu.trans (Nat.mul_le_mul_left 2 hpoly),
    explicit_order hs c hm p 1 (by decide) (by rwa [pow_one]) (by rwa [pow_one]) (by rwa [pow_one])⟩

#print axioms prime_certificates

/-- The same correspondence over a polynomially bounded power of any
fixed prime, with an explicit irreducible modulus for that power. -/
theorem power_certificates {s n m : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (k : ℕ → ℕ) (B : ℕ) (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3)
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ d : ℕ, 0 < d ∧ target B s ≤ p^d ∧ p^d ≤ p * target B s ∧
      p^d ≤ p * ((B + 2^128)*s^5) ∧
      Certified (modulus p d) (monic p d) (k (p^d)) {b // c.accepted b} := by
  obtain ⟨hb,ha,hlog,hpoly⟩ := target_bounds B hs
  obtain ⟨d,hd,hl,hu⟩ := power_order ha hp.out
  obtain ⟨lo,up⟩ := hk _ (hb.trans hl)
  exact ⟨d,hd,hl,hu,hu.trans (Nat.mul_le_mul_left p hpoly),
    explicit_order hs c hm p d hd (hlog.trans (Nat.cast_le.mpr hl)) lo up⟩

#print axioms power_certificates

/-- This particular cap needs no eventual-range assumption. -/
theorem johnson_range (q : ℕ) (hq : 2 ≤ q) :
    johnson q ≤ johnson q ∧ johnson q ≤ q / 3 := by
  have hs := small hq (maximal hq).1
  have hj := Nat.le_self_pow (by decide : 2 ≠ 0) (johnson q)
  exact ⟨le_rfl, by omega⟩

#print axioms johnson_range

end Andreev.Network
