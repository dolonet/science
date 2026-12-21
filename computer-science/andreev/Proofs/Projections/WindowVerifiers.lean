import FrequentOrders
import VerifierRoom
import DegreeWindow

namespace Andreev.Cuts

open Andreev.Network Andreev.Bit

theorem window_verifiers (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {q k : ℕ → ℕ} (card : ∀ i, Fintype.card (K i) = q i)
    (hk : ∀ i, k (q i) < q i) (h : DegreeWindow q k) : FrequentVerifiers K q k := by
  obtain ⟨A, θ, hA, hθ, _, N, window⟩ := h
  obtain ⟨r, hr, M, room⟩ := window_room hθ
  obtain ⟨e, he⟩ := exists_nat_ge (2 / r)
  let d := e + 1
  have hd : 1 ≤ d := Nat.le_add_left 1 e
  have hr_d : 2 ≤ (d : ℝ) * r := by
    have he' := (div_le_iff hr).mp he
    have hed : (e : ℝ) ≤ d := by exact_mod_cast Nat.le_succ e
    exact he'.trans (mul_le_mul_of_nonneg_right hed hr.le)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨(d : ℝ) * A, ?_, max 48504000000 (max N M), ?_⟩
  · have := mul_le_mul_of_nonneg_right hd' (by linarith : 0 ≤ A)
    linarith
  intro s hs
  obtain ⟨hsC, hsNM⟩ := max_le_iff.mp hs
  obtain ⟨hsN, hsM⟩ := max_le_iff.mp hsNM
  have hs2 : 2 ≤ s := (by decide : 2 ≤ 48504000000).trans hsC
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs_pow : s ≤ s^d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < s) hd
  obtain ⟨i, low, high, gap⟩ := window (s^d) (hsN.trans hs_pow)
  have hroom := room (q i) (k (q i)) (hsM.trans (hs_pow.trans low)) gap
  have low' : (s : ℝ)^d ≤ q i := by exact_mod_cast low
  refine ⟨i, ?_, verifier_room (K i) hs2 (by simpa only [card i] using hk i) ?_⟩
  · rw [Real.rpow_natCast_mul (by positivity)]
    exact_mod_cast high
  rw [card i]
  calc
    (48504000000 : ℝ) * s ≤ (s : ℝ)^2 := by
      have hsC' : (48504000000 : ℝ) ≤ s := by exact_mod_cast hsC
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hsC' (Nat.cast_nonneg s)
    _ ≤ (s : ℝ)^((d : ℝ) * r) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 hr_d
    _ = ((s : ℝ)^d)^r := Real.rpow_natCast_mul (by positivity) d r
    _ ≤ (q i : ℝ)^r := Real.rpow_le_rpow (by positivity) low' hr.le
    _ ≤ pointBound (q i) (k (q i)) := hroom

#print axioms Andreev.Cuts.window_verifiers

end Andreev.Cuts
