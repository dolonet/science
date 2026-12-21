import CompleteDefs

namespace Andreev.Trace.Sharp

open Polynomial

private theorem rootMultiplicityPow {K : Type} [Field K] {F : K[X]}
    (hf : F ≠ 0) (n : ℕ) :
    (F ^ n).rootMultiplicity 0 = n * F.rootMultiplicity 0 := by
  induction n with
  | zero =>
    rw [pow_zero, rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_one, Nat.zero_mul]
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf),
      ih, Nat.succ_mul]

theorem obstruction {K : Type} [Field K] {p : ℕ} (hp : 1 < p)
    {N C G : K[X]} (hn : N ≠ 0) (hlt : N.rootMultiplicity 0 < p * C.rootMultiplicity 0)
    (hc : C ≠ 0) (e : N = delta p C G) : p ∣ N.rootMultiplicity 0 := by
  have he : N = G ^ p - C ^ (p - 1) * G := e
  have hg : G ≠ 0 := by
    intro hg
    apply hn
    rw [he, hg, zero_pow (by omega : p ≠ 0), mul_zero, sub_zero]
  let r := G.rootMultiplicity 0
  let c := C.rootMultiplicity 0
  change N.rootMultiplicity 0 < p * c at hlt
  have hpow : (G ^ p).rootMultiplicity 0 = p * r :=
    rootMultiplicityPow hg p
  have hmul : (C ^ (p - 1) * G).rootMultiplicity 0 = (p - 1) * c + r := by
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hc) hg),
      rootMultiplicityPow hc]
  have hneg : (-(C ^ (p - 1) * G)).rootMultiplicity 0 = (p - 1) * c + r := by
    rw [rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_neg,
      ← rootMultiplicity_eq_natTrailingDegree', hmul]
  have hdiff : G ^ p + -(C ^ (p - 1) * G) = N := by
    rw [← sub_eq_add_neg, ← he]
  have hmin := rootMultiplicity_add 0 (show G ^ p + -(C ^ (p - 1) * G) ≠ 0
    by rw [hdiff]; exact hn)
  rw [hdiff, hpow, hneg] at hmin
  have hsplit (n : ℕ) : p * n = (p - 1) * n + n := calc
    p * n = (p - 1 + 1) * n := by congr 1; omega
    _ = (p - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
  have hrc : r < c := by
    by_contra! hcr
    have ha := Nat.mul_le_mul_left p hcr
    have hb : p * c ≤ (p - 1) * c + r := by rw [hsplit c]; omega
    omega
  have hab : p * r < (p - 1) * c + r := by
    rw [hsplit r]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hrc (by omega)) r
  have hsum : N + C ^ (p - 1) * G = G ^ p := by rw [he, sub_add_cancel]
  have hmin' := rootMultiplicity_add 0 (show N + C ^ (p - 1) * G ≠ 0
    by rw [hsum]; exact pow_ne_zero p hg)
  rw [hsum, hpow, hmul] at hmin'
  exact ⟨r, by omega⟩

end Andreev.Trace.Sharp

#print axioms Andreev.Trace.Sharp.obstruction
