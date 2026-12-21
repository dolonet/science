import Pins
import Mathlib.Data.Real.Sqrt

namespace Andreev.Trace

private theorem le_of_sq_le {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hn
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left (lt_of_not_ge hn) (by decide))

private theorem height_sq (h : ℕ) (hh : 3 ≤ h) : h^2 ≤ 4 * 2^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hmul := Nat.mul_le_mul_right h hh
    calc
      (h + 1)^2 ≤ 2 * h^2 := by nlinarith only [hh, hmul]
      _ ≤ 2 * (4 * 2^h) := Nat.mul_le_mul_left _ ih
      _ = 4 * 2^(h + 1) := by rw [pow_succ 2 h]; ac_rfl

/-- The small-characteristic trace construction with two coordinates fits
both the split-power degree bound and the field's row budget. -/
theorem small_room {p h m k : ℕ} (hp : 2 ≤ p) (hsmall : p ≤ 3) (hm : 0 < m)
    (hs : (200 : ℝ) * (↑(6*m : ℕ) : ℝ) ≤ Real.sqrt (p^h : ℕ))
    (hd : 6*m ≤ k/3) (hu : k ≤ p^h/3) :
    2 < h ∧ 7*m ≤ p^((h-1)/2) ∧ (p-1)*(7*m) ≤ k+1 ∧
      h*((p-1)*(7*m)) + m + k ≤ p^h := by
  let q := p^h
  have hsq : (1200 * m)^2 ≤ q := by
    have hs' : ((1200 * m : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
      have hscale : (200 : ℝ) * 6 = 1200 := by norm_num
      simpa only [q, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, hscale] using hs
    exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hs'
  have hlarge : 3 ≤ h := by
    by_contra hnot
    have hq : q ≤ 9 := calc
      _ ≤ 3^h := Nat.pow_le_pow_left hsmall _
      _ ≤ 3^2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmin : (1200 * 1)^2 ≤ (1200 * m)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hm) 2
    omega
  let s := p^((h-1)/2)
  have hsplit : q ≤ (3 * s)^2 := calc
    q ≤ p^(2 + ((h-1)/2)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (p * s)^2 := by dsimp [s]; rw [pow_add, pow_mul p ((h-1)/2), mul_pow]
    _ ≤ (3 * s)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hsmall) 2
  have hc : 7 * m ≤ s := by
    have h := le_of_sq_le (hsq.trans hsplit)
    omega
  have hw : (p-1)*(7*m) ≤ 14*m := calc
    _ ≤ 2*(7*m) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hhq : h^2 ≤ 4*q := (height_sq h hlarge).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp h))
  have hRowsSq : (3*(h*(14*m)))^2 ≤ q^2 := calc
    _ = h^2*(42*m)^2 := by ring
    _ ≤ (4*q)*(42*m)^2 := Nat.mul_le_mul_right _ hhq
    _ = q*(84*m)^2 := by ring
    _ ≤ q*(1200*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ q^2 := by rw [pow_two q]; exact Nat.mul_le_mul_left _ hsq
  have hRows := le_of_sq_le hRowsSq
  have hmRows : 3*m ≤ q := calc
    _ ≤ 1200*m := by omega
    _ ≤ (1200*m)^2 := Nat.le_self_pow (by decide) _
    _ ≤ q := hsq
  have hweight := Nat.mul_le_mul_left h hw
  change k ≤ q/3 at hu
  exact ⟨hlarge, hc, by omega, by omega⟩

#print axioms small_room

end Andreev.Trace
