import FrequentOrders

namespace Andreev.Cuts

open DG29.NW

theorem verifier_cycles (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {q k : ℕ → ℕ} (h : FrequentVerifiers K q k) : FrequentCycles K q k := by
  obtain ⟨A, hA, N, hN⟩ := h
  refine ⟨4*A, by linarith, max N 512, ?_⟩
  intro n hn
  have hlarge : 512 ≤ n+2 := (le_max_right N 512).trans hn
  have hpow : n+2 ≤ (n+2)^4 := by
    calc
      n+2 = (n+2)^1 := by rw [pow_one]
      _ ≤ (n+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨i, hi, hreal⟩ := hN ((n+2)^4) (((le_max_left N 512).trans hn).trans hpow)
  have hsize : 512*(n+1)^3 ≤ (n+2)^4 := by
    calc
      _ ≤ (n+2)*(n+2)^3 :=
        Nat.mul_le_mul hlarge (Nat.pow_le_pow_left (by omega) 3)
      _ = _ := by ring
  refine ⟨i, ?_, all_cycles n (hreal.smaller hsize)⟩
  calc
    (q i : ℝ) ≤ (((n+2)^4 : ℕ) : ℝ)^A := hi
    _ = ((n+2 : ℕ) : ℝ)^(4*A) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

#print axioms Andreev.Cuts.verifier_cycles

end Andreev.Cuts
