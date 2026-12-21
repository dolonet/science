import UniversalCircuit
import JohnsonField

namespace Andreev.Bit

/-- The Johnson cutoff leaves room for the enlarged universal-circuit size. -/
theorem universal_johnson_room (A : ℕ) :
    ∃ B : ℕ, ∀ {s q k : ℕ}, 2 ≤ s → 2 ≤ q →
      (B : ℝ) * (s : ℝ)^2 * (Real.logb 2 s)^5 ≤ (q : ℝ) →
      DG285.Plane.johnson q ≤ k →
      (A : ℝ) * (s : ℝ) * Real.logb 2 s * Real.logb 2 q ≤
        min (k : ℝ) (Real.sqrt q) ∧ DG285.Plane.johnson q ≤ q / 3 := by
  let M := A + 1
  let E := A + 2
  refine ⟨2^128 * (2*M)^2 * E^3, ?_⟩
  intro s q k hs hq hfield hk
  let L := Nat.log 2 s + 1
  let S := M * s * L
  let R := Real.logb 2 s
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hsReal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsPos : (0 : ℝ) < s := by positivity
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqLog : 0 ≤ Real.logb 2 q :=
    (Real.logb_pos hbase (hbase.trans_le hqReal)).le
  have hR : 1 ≤ R := by
    change 1 ≤ Real.logb 2 s
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) hsReal
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hsPow : 2^(Nat.log 2 s) ≤ s := Nat.pow_log_le_self _ (by omega)
  have hlogLo : ((Nat.log 2 s : ℕ) : ℝ) ≤ R := by
    have H : (2 : ℝ)^(Nat.log 2 s) ≤ s := by exact_mod_cast hsPow
    change ((Nat.log 2 s : ℕ) : ℝ) ≤ Real.logb 2 s
    rw [← Real.logb_le_logb hbase (by positivity) hsPos] at H
    simpa [Real.logb_pow (by norm_num : (0 : ℝ) < 2), Real.logb_self_eq_one hbase] using H
  have hlogHi : R ≤ (L : ℝ) := by
    have H : s < 2^L := Nat.lt_pow_succ_log_self (by decide) s
    refine le_of_lt ((Real.logb_lt_iff_lt_rpow hbase hsPos).2 ?_)
    rw [Real.rpow_natCast]
    exact_mod_cast H
  have hL : (L : ℝ) ≤ 2 * R := by
    dsimp [L]
    push_cast
    linarith
  have hSGe : s ≤ S := by
    dsimp [S, M, L]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hS : 2 ≤ S := hs.trans hSGe
  have hSPos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hSsize : (S : ℝ) ≤ 2 * M * (s : ℝ) * R := by
    calc
      (S : ℝ) = (M : ℝ) * (s : ℝ) * (L : ℝ) := by dsimp [S]; push_cast; rfl
      _ ≤ (M : ℝ) * (s : ℝ) * (2 * R) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  have hSsizeLog : Real.logb 2 S ≤ (E : ℝ) * R := by
    have hLn : L ≤ s := (Nat.succ_le_of_lt (Nat.lt_two_pow _)).trans hsPow
    have hMn : M ≤ s^A :=
      (Nat.succ_le_of_lt (Nat.lt_two_pow A)).trans (Nat.pow_le_pow_left hs _)
    have hSn : S ≤ s^E := calc
      S ≤ s^A * s * s := Nat.mul_le_mul (Nat.mul_le_mul hMn le_rfl) hLn
      _ = s^E := by simp only [E, pow_succ]
    have hSr : (S : ℝ) ≤ (s : ℝ)^E := by exact_mod_cast hSn
    have H := Real.logb_le_logb_of_le hbase hSPos hSr
    rwa [Real.logb_pow hsPos] at H
  have hSLogNonneg : 0 ≤ Real.logb 2 S := by
    refine (Real.logb_pos hbase ?_).le
    exact_mod_cast (show 1 < S by omega)
  have hfieldS : (2 : ℝ)^128 * (S : ℝ)^2 * (Real.logb 2 S)^3 ≤ (q : ℝ) := calc
    _ ≤ (2 : ℝ)^128 * (2 * M * (s : ℝ) * R)^2 * ((E : ℝ) * R)^3 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left hSPos.le hSsize 2) (by positivity))
        (pow_le_pow_left hSLogNonneg hSsizeLog 3) (by positivity) (by positivity)
    _ = ((2^128 * (2*M)^2 * E^3 : ℕ) : ℝ) * (s : ℝ)^2 * R^5 := by
      push_cast
      ring
    _ ≤ (q : ℝ) := hfield
  obtain ⟨hroom, hcap⟩ := Andreev.Routing.johnson_ceil hS hq
    (Andreev.Routing.log_growth hS hq hfieldS)
  refine ⟨?_ , hcap⟩
  have hAM : (A : ℝ) ≤ M := by exact_mod_cast (show A ≤ M by omega)
  have hbudget : (A : ℝ) * (s : ℝ) * R * Real.logb 2 q ≤
      (48504000000 : ℝ) * S * Real.logb 2 q := by
    apply mul_le_mul_of_nonneg_right _ hqLog
    calc
      _ ≤ (M : ℝ) * (s : ℝ) * (L : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hAM hsPos.le) hlogHi hR0 (by positivity)
      _ = (S : ℝ) := by dsimp [S]; push_cast; rfl
      _ ≤ (48504000000 : ℝ) * S := by
        exact le_mul_of_one_le_left hSPos.le (by norm_num)
  exact hbudget.trans (hroom.trans (min_le_min (by exact_mod_cast hk) le_rfl))

#print axioms universal_johnson_room

end Andreev.Bit
