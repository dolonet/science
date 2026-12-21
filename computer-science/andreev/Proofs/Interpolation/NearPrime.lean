import NearGrowth
import NearTarget
import HighMargin
import LogMargin

namespace Andreev.Bit

/-- A polynomial field-size threshold for prime orders and caps with a power gap. -/
theorem near_prime {ε : ℝ} (pos : 0 < ε) (k : ℕ → ℕ) (B : ℕ)
    (gap : ∀ q : ℕ, q.Prime → B ≤ q →
      (q : ℝ)^ε ≤ k q ∧ (k q : ℝ) ≤ q - (q : ℝ)^(1/2+ε)) :
    ∃ N C d : ℕ, 1 ≤ d ∧ ∀ s q : ℕ, q.Prime → nearTarget N C d s ≤ q →
      (194016000000 : ℝ) * s * Real.logb 2 q ≤ highMargin q (k q) := by
  let r := ε / 4
  have hr : 0 < r := div_pos pos (by norm_num)
  obtain ⟨M, logBound⟩ := Andreev.Network.log_margin hr
  obtain ⟨d, hd, grow⟩ := near_growth hr
  let N := B + M
  let C := 194016000000
  refine ⟨N, C, d, hd, ?_⟩
  intro s q hq large
  let x := 2 + N + C * s
  have two : 2 ≤ x := (Nat.le_add_right 2 N).trans (Nat.le_add_right _ _)
  have lower : x ≤ q := (nearTarget_le hd).trans large
  have cutoff : N ≤ q :=
    ((Nat.le_add_left N 2).trans (Nat.le_add_right _ _)).trans lower
  have ⟨degree, tail⟩ := gap q hq ((Nat.le_add_right B M).trans cutoff)
  have qOne : (1 : ℝ) ≤ q := by
    exact_mod_cast (show 1 ≤ q by have := hq.two_le; omega)
  have qPos : (0 : ℝ) < q := zero_lt_one.trans_le qOne
  have logNonneg : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) qOne
  have logarithm : Real.logb 2 (q : ℝ) ≤ (q : ℝ) ^ (3*r) := by
    by_cases small : Real.logb 2 (q : ℝ) ≤ 1
    · exact small.trans (Real.one_le_rpow qOne (by positivity))
    · have h := logBound q ((Nat.le_add_left M B).trans cutoff)
      nlinarith [mul_nonneg logNonneg (sub_nonneg.mpr (le_of_not_ge small))]
  have linear : (194016000000 : ℝ) * s ≤ (x : ℝ) := by
    exact_mod_cast (Nat.le_add_left (C * s) (2 + N))
  have demand : (194016000000 : ℝ) * s * Real.logb 2 q ≤ (q : ℝ)^ε := by
    calc
      _ ≤ (q : ℝ)^r * (q : ℝ)^(3*r) :=
        mul_le_mul (linear.trans (grow x q two large)) logarithm logNonneg
          (Real.rpow_nonneg qPos.le _)
      _ = (q : ℝ)^ε := by
        rw [← Real.rpow_add qPos, show r + 3*r = ε by dsimp [r]; ring]
  refine demand.trans (le_min degree ?_)
  apply (le_div_iff (Real.sqrt_pos.2 qPos)).mpr
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add qPos, add_comm ε]
  exact le_sub_comm.mp tail

end Andreev.Bit

#print axioms Andreev.Bit.near_prime
