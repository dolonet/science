import DirectSupport
import FactorialTail
import SupportLog

namespace Andreev.Direct

open Andreev.Projection DG29.NW

/-- An eventual polynomial bound on the field order and a subpower degree bound
give an arbitrarily small power bound on the log of the source monomial count. -/
theorem tiny_degree_log {q k : ℕ → ℕ} (hq : ∀ m, 2 ≤ q m)
    (poly : ∃ C P : ℕ, ∀ m ≥ P, q m ≤ m ^ C)
    (subpower : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      (k m : ℝ) + 1 ≤ (q m : ℝ) ^ ε)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, Real.logb 2 ((q m : ℝ) ^ (k m + 1)) ≤ a * (m : ℝ) ^ δ := by
  obtain ⟨C, P, hP⟩ := poly
  let r := δ / 3
  let ε := r / ((C : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Q, hQ⟩ := subpower ε hε
  let d := ε * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := mul_pos hε hlog
  let B := 1 / (a * d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨T, hT⟩ := exists_nat_ge (B ^ r⁻¹)
  refine ⟨max 1 (max P (max Q T)), fun m hm => ?_⟩
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmPos : 0 < (m : ℝ) := zero_lt_one.trans_le hmOne
  have hqOne : (1 : ℝ) ≤ q m := by exact_mod_cast (show 1 ≤ q m by have := hq m; omega)
  have hqPos : 0 < (q m : ℝ) := zero_lt_one.trans_le hqOne
  have order : (q m : ℝ) ≤ (m : ℝ) ^ C := by
    exact_mod_cast hP m (by omega)
  have degreeScale : (q m : ℝ) ^ ε ≤ (m : ℝ) ^ r := by
    calc
      _ ≤ ((m : ℝ) ^ C) ^ ε := Real.rpow_le_rpow hqPos.le order hε.le
      _ = (m : ℝ) ^ ((C : ℝ) * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmPos.le]
      _ ≤ (m : ℝ) ^ r := by
        apply Real.rpow_le_rpow_of_exponent_le hmOne
        have hscale : ((C : ℝ) + 1) * ε = r := by
          dsimp [ε]
          rw [mul_div_cancel₀ _ (by positivity : (C : ℝ) + 1 ≠ 0)]
        linarith
  have logScale : Real.logb 2 (q m) ≤ (m : ℝ) ^ r / d := by
    have h := div_le_div_of_nonneg_right (Real.log_le_rpow_div hqPos.le hε) hlog.le
    rw [Real.log_div_log, div_div] at h
    exact h.trans (div_le_div_of_nonneg_right degreeScale hd.le)
  have absorb : B ≤ (m : ℝ) ^ r := by
    have hmT : (T : ℝ) ≤ m := by exact_mod_cast (show T ≤ m by omega)
    rw [← Real.rpow_inv_rpow hB hr.ne']
    exact Real.rpow_le_rpow (Real.rpow_nonneg hB _) (hT.trans hmT) hr.le
  have reciprocal : 1 / d ≤ a * (m : ℝ) ^ r := by
    calc
      1 / d = a * B := by dsimp [B]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left absorb ha.le
  calc
    Real.logb 2 ((q m : ℝ) ^ (k m + 1)) =
        ((k m : ℝ) + 1) * Real.logb 2 (q m) := by
      rw [Real.logb_pow hqPos, Nat.cast_add, Nat.cast_one]
    _ ≤ (m : ℝ) ^ r * ((m : ℝ) ^ r / d) :=
      mul_le_mul ((hQ m (by omega)).trans degreeScale) logScale
        (Real.logb_nonneg (by norm_num) hqOne) (Real.rpow_nonneg hmPos.le _)
    _ = ((m : ℝ) ^ r * (m : ℝ) ^ r) * (1 / d) := by ring
    _ ≤ ((m : ℝ) ^ r * (m : ℝ) ^ r) * (a * (m : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left reciprocal (by positivity)
    _ = a * (m : ℝ) ^ δ := by
      rw [show δ = r + r + r by dsimp [r]; ring,
        Real.rpow_add hmPos (r + r) r, Real.rpow_add hmPos r r]
      ring

/-- The pointwise log budget contradicts the exact support size of directed HC. -/
theorem tiny_degree_no_projection {K F : Type} [Field K] [Fintype K] [Field F]
    {n k : ℕ} (hn : 1 ≤ n)
    (budget : Real.logb 2 ((Fintype.card K : ℝ) ^ (k + 1)) ≤ ((n : ℝ) + 2) / 4) :
    ¬ IsProjection (nisanWigderson K F k) (HC F n) := by
  intro proj
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have upper := support_log (m := n + 2) hq (by simpa using direct_support proj)
  have lower := factorial_log (n + 2) 2 (by decide) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at lower
  rw [Real.logb_pow (by exact_mod_cast (show 0 < Fintype.card K by omega)),
    Nat.cast_add, Nat.cast_one] at budget
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The threshold is independent of the coefficient field and the choice of
indexing field of the given order. In `HC F n` the vertex count is `n + 2`. -/
theorem tiny_degree_eventual {q k : ℕ → ℕ} (hq : ∀ m, 2 ≤ q m)
    (poly : ∃ C P : ℕ, ∀ m ≥ P, q m ≤ m ^ C)
    (subpower : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      (k m : ℝ) + 1 ≤ (q m : ℝ) ^ ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n + 2 → ∀ (K F : Type) [Field K] [Fintype K] [Field F],
      Fintype.card K = q (n + 2) →
      ¬ IsProjection (nisanWigderson K F (k (n + 2))) (HC F n) := by
  obtain ⟨N, hN⟩ := tiny_degree_log hq poly subpower
    (a := 1 / 4) (δ := 1) (by norm_num) (by norm_num)
  refine ⟨max 3 N, fun n hn K F _ _ _ card => tiny_degree_no_projection (by omega) ?_⟩
  have h := hN (n + 2) (by omega)
  rw [Real.rpow_one, Nat.cast_add, Nat.cast_ofNat] at h
  rw [card]
  linarith

#print axioms Andreev.Direct.tiny_degree_log
#print axioms Andreev.Direct.tiny_degree_no_projection
#print axioms Andreev.Direct.tiny_degree_eventual

end Andreev.Direct
