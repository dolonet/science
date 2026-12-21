import RawCircuit
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Cost

theorem blocks {u t s : ℕ} (hu : 2 ≤ u) (ht : t = 5 * u) (hs : (t+4)^2 ≤ s) :
    ∃ L w : ℕ, 0 < w ∧ L+t*w+1+L*(t+1) ≤ s ∧
      (1 - 1 / (u : ℝ)) * s ≤ (L : ℝ) * t ∧ s ≤ 2*((t+4)*t)*w := by
  let L := s / (t + 4)
  let w := s / ((t + 4) * t)
  have ht_pos : 0 < t := by omega
  have hbase : 0 < t + 4 := by omega
  have hwidth : 0 < (t + 4) * t := Nat.mul_pos hbase ht_pos
  have hL : t + 4 ≤ L :=
    (Nat.le_div_iff_mul_le hbase).2 (by simpa [pow_two] using hs)
  have hw_def : w = L / t := (Nat.div_div_eq_div_mul _ _ _).symm
  have hw : 0 < w := by
    rw [hw_def]
    exact Nat.div_pos (by omega) ht_pos
  have htw : t * w ≤ L := by
    rw [hw_def, Nat.mul_comm]
    exact Nat.div_mul_le_self L t
  have hfloor : L * (t + 4) ≤ s := Nat.div_mul_le_self s (t + 4)
  have hnext : s < (L + 1) * (t + 4) :=
    (Nat.div_lt_iff_lt_mul hbase).1 (Nat.lt_succ_self L)
  have hceil : s ≤ L * (t + 5) := by
    calc
      s ≤ (L + 1) * (t + 4) := hnext.le
      _ = L * (t + 4) + (t + 4) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ L * (t + 4) + L := Nat.add_le_add_left hL _
      _ = L * (t + 5) := by ring
  refine ⟨L, w, hw, ?_, ?_, ?_⟩
  · calc
      L + t * w + 1 + L * (t + 1) ≤ L + L + L + L * (t + 1) := by omega
      _ = L * (t + 4) := by ring
      _ ≤ s := hfloor
  · have hu_real : (2 : ℝ) ≤ u := by exact_mod_cast hu
    have hu_pos : (0 : ℝ) < u := by linarith
    have ht_real : (t : ℝ) = 5 * u := by exact_mod_cast ht
    have hceil_real : (s : ℝ) ≤ (L : ℝ) * ((t : ℝ) + 5) := by exact_mod_cast hceil
    have hcoeff : (0 : ℝ) ≤ 1 - 1 / (u : ℝ) := by
      exact sub_nonneg.mpr ((div_le_iff hu_pos).2 (by linarith))
    have hratio : (1 - 1 / (u : ℝ)) * ((t : ℝ) + 5) ≤ t := by
      have hquot : 1 - 1 / (u : ℝ) = ((u : ℝ) - 1) / u := by
        rw [sub_div, div_self (ne_of_gt hu_pos)]
      rw [hquot, div_mul_eq_mul_div, div_le_iff hu_pos, ht_real]
      nlinarith
    calc
      (1 - 1 / (u : ℝ)) * s ≤ (1 - 1 / (u : ℝ)) * ((L : ℝ) * ((t : ℝ) + 5)) :=
        mul_le_mul_of_nonneg_left hceil_real hcoeff
      _ = ((1 - 1 / (u : ℝ)) * ((t : ℝ) + 5)) * L := by ring
      _ ≤ (t : ℝ) * L := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg L)
      _ = (L : ℝ) * t := mul_comm _ _
  · have hnext' : s < (w + 1) * ((t + 4) * t) :=
      (Nat.div_lt_iff_lt_mul hwidth).1 (Nat.lt_succ_self w)
    calc
      s ≤ (w + 1) * ((t + 4) * t) := hnext'.le
      _ ≤ (2 * w) * ((t + 4) * t) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((t + 4) * t) * w := by ring

#print axioms Andreev.Cost.blocks

end Andreev.Cost
