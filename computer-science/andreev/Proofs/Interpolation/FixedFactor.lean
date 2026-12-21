import FixedParity
import PointBound

namespace Andreev.Bit

theorem point_to_fixed {p h k : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h) {a : ℝ} (ha : 0 ≤ a)
    (room : (p : ℝ) * a ≤ pointBound (p^h) k) :
    a * Real.logb 2 ((p^h : ℕ) : ℝ) ≤ fixedMargin p h k := by
  have hpow : 2^h ≤ p^h := Nat.pow_le_pow_left hp h
  have hq : 2 ≤ p^h := (show 2 ≤ 2^h by
    calc
      2 = 2^1 := (pow_one 2).symm
      _ ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)).trans hpow
  let L := Real.logb 2 ((p^h : ℕ) : ℝ)
  have hL : (h : ℝ) ≤ L := by
    have hpowReal : (2 : ℝ)^h ≤ ((p^h : ℕ) : ℝ) := by exact_mod_cast hpow
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpowReal
    simpa [L, Real.logb_pow (by norm_num : (0 : ℝ) < 2),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hp0 : 0 < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rcases (point_room hq).mp room with ⟨hmin, hgap⟩
  change (p : ℝ) * a * L ≤ min (k : ℝ) (Real.sqrt ((p^h : ℕ) : ℝ)) at hmin
  change (p : ℝ) * a * L * L ≤ ((p^h : ℕ) : ℝ) - k at hgap
  unfold fixedMargin
  refine le_min ?_ (le_min ?_ ?_)
  · calc
      a * L ≤ (p : ℝ) * (a * L) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp1 (mul_nonneg ha hL0)
      _ = (p : ℝ) * a * L := (mul_assoc _ _ _).symm
      _ ≤ (k : ℝ) := (le_min_iff.mp hmin).1
  · apply le_trans _ (fixed_lower hp hh)
    apply (le_div_iff hp0).mpr
    calc
      a * L * (p : ℝ) = (p : ℝ) * a * L := by ring
      _ ≤ _ := (le_min_iff.mp hmin).2
  · apply (le_div_iff (by positivity)).mpr
    calc
      a * L * ((h*p : ℕ) : ℝ) = (p : ℝ) * a * L * (h : ℝ) := by
        push_cast
        ring
      _ ≤ (p : ℝ) * a * L * L :=
        mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg hp0.le ha) hL0)
      _ ≤ _ := hgap

end Andreev.Bit

#print axioms Andreev.Bit.point_to_fixed
