import TraceKernelBase
import Mathlib.FieldTheory.Finite.Basic

open Polynomial
open scoped BigOperators Classical

namespace DG29.TraceKernel

variable {K : Type*} [Field K] [CharP K 2]

local instance selectorFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem coeff_binary_pow_zero (Q : K[X]) (s n : ℕ) (hn : ¬2 ^ s ∣ n) :
    (Q ^ (2 ^ s)).coeff n = 0 := by
  let φ := iterateFrobenius K[X] 2 s
  change (φ Q).coeff n = 0
  have he : Q = ∑ i ∈ Q.support, C (Q.coeff i) * X ^ i := by
    exact (sum_C_mul_X_pow_eq Q).symm
  have hφ : φ Q = ∑ i ∈ Q.support, φ (C (Q.coeff i) * X ^ i) := by
    conv_lhs => rw [he]
    rw [map_sum]
  rw [hφ]
  simp only [φ, iterateFrobenius_def, finset_sum_coeff, mul_pow, ← C_pow, ← pow_mul,
    coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  intro h
  exact hn ⟨i, by simpa [Nat.mul_comm] using h⟩

private theorem coeff_mul_binary_pow_low (B Q : K[X]) (s n : ℕ) (hn : n < 2 ^ s) :
    (B * Q ^ (2 ^ s)).coeff n = B.coeff n * (Q.coeff 0) ^ (2 ^ s) := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp only [coeff_zero_eq_eval_zero, eval_pow]
  · intro ⟨i, j⟩ hij hne
    have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
    have hj : 0 < j := by
      by_contra h
      have hh : j = 0 := by omega
      subst j
      simp_all
    have hjlt : j < 2 ^ s := by omega
    rw [coeff_binary_pow_zero Q s j (fun hd =>
      (not_le_of_gt hjlt) (Nat.le_of_dvd hj hd)), mul_zero]

private theorem coeff_mul_binary_pow_multiple (B Q : K[X]) (s n : ℕ)
    (hdeg : B.natDegree < 2 ^ s) (h0 : B.coeff 0 = 0) (hn : 2 ^ s ∣ n) :
    (B * Q ^ (2 ^ s)).coeff n = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨i, j⟩ hij
  by_cases hj : 2 ^ s ∣ j
  · have hi : 2 ^ s ∣ i := by
      have hs : 2 ^ s ∣ i + j := (Finset.mem_antidiagonal.mp hij).symm ▸ hn
      exact (Nat.dvd_add_iff_left hj).mpr hs
    by_cases h : i = 0
    · simp [h, h0]
    · have hlt : B.natDegree < i :=
        hdeg.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hi)
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  · rw [coeff_binary_pow_zero Q s j hj, mul_zero]

/-- The selector polynomial from the trace-kernel proof. -/
noncomputable def selector (T : Finset K) (t₀ : K) (a : ℕ) : K[X] :=
  ((X - C t₀) ^ (2 ^ a) * locator (T.erase t₀)) *
    locator (T.erase t₀) ^ (2 ^ (a + 1))

theorem selector_vanishes (T : Finset K) {t₀ : K} (a : ℕ) {t : K} (ht : t ∈ T) :
    (selector T t₀ a).eval t = 0 := by
  by_cases he : t = t₀
  · subst t
    simp [selector, zero_pow (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0))]
  · have hl := (locator_eval_zero (T.erase t₀) t).mpr (Finset.mem_erase.mpr ⟨he, ht⟩)
    simp [selector, hl]

private theorem selector_low_degree (T : Finset K) {t₀ : K} (ht₀ : t₀ ∈ T) (a : ℕ)
    (hsize : T.card ≤ 2 ^ a) :
    (((X - C t₀) ^ (2 ^ a) * locator (T.erase t₀)) : K[X]).natDegree < 2 ^ (a + 1) := by
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow, natDegree_X_sub_C, locator_degree, Finset.card_erase_of_mem ht₀,
    mul_one, pow_succ]
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t₀, ht₀⟩
  omega

theorem selector_degree (T : Finset K) {t₀ : K} (ht₀ : t₀ ∈ T) (a : ℕ)
    (hsize : T.card ≤ 2 ^ a) :
    (selector T t₀ a).natDegree < 2 ^ (2 * (a + 1)) - 1 := by
  let P := 2 ^ (a + 1)
  have hP : 0 < P := pow_pos (by decide) _
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t₀, ht₀⟩
  have hstep : (T.card - 1) * P + P = T.card * P := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hlt : (selector T t₀ a).natDegree < T.card * P := by
    unfold selector
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow, locator_degree, Finset.card_erase_of_mem ht₀, mul_comm (2 ^ (a + 1))]
    change (((X - C t₀) ^ (2 ^ a) * locator (T.erase t₀)) : K[X]).natDegree +
      (T.card - 1) * P < T.card * P
    have hlow := selector_low_degree T ht₀ a hsize
    change _ < P at hlow
    omega
  have hsm : T.card < P := by
    dsimp [P]
    rw [pow_succ]
    omega
  have hbig := Nat.mul_lt_mul_of_pos_right hsm hP
  have he : P * P = 2 ^ (2 * (a + 1)) := by
    dsimp [P]
    rw [← pow_add, two_mul]
  rw [← he]
  omega

/-- Only the coefficient at the designated pole and the last exponent below the break survives. -/
theorem selector_coeff (T : Finset K) {t₀ : K} (ht₀ : t₀ ∈ T) {t : K} (ht : t ∈ T)
    (a j : ℕ) (hsize : T.card ≤ 2 ^ a) :
    ((selector T t₀ a).comp (X + C t)).coeff (2 ^ j) =
      if t = t₀ ∧ j = a then ((locator (T.erase t₀)).eval t₀) ^ (2 ^ (a + 1) + 1)
      else 0 := by
  let L := locator (T.erase t₀)
  let B := ((X - C t₀) ^ (2 ^ a) * L).comp (X + C t)
  let Q := L.comp (X + C t)
  have he : (selector T t₀ a).comp (X + C t) = B * Q ^ (2 ^ (a + 1)) := by
    simp only [selector, mul_comp, pow_comp, B, Q, L]
  rw [he]
  by_cases hj : j < a + 1
  · rw [coeff_mul_binary_pow_low _ _ _ _ (Nat.pow_lt_pow_right (by decide) hj)]
    have hQ : Q.coeff 0 = L.eval t := by
      simp only [Q, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
    rw [hQ]
    by_cases htEq : t = t₀
    · subst t
      have hB : B = X ^ (2 ^ a) * Q := by
        simp only [B, Q, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
      rw [hB]
      by_cases haj : j = a
      · subst j
        rw [if_pos ⟨rfl, rfl⟩]
        have h := coeff_X_pow_mul Q (2 ^ a) 0
        rw [zero_add, hQ] at h
        rw [h]
        change (L.eval t₀) * (L.eval t₀) ^ (2 ^ (a + 1)) = _
        rw [pow_succ (L.eval t₀), mul_comm]
      · rw [if_neg (fun h => haj h.2), coeff_X_pow_mul', if_neg, zero_mul]
        exact not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega))
    · have hl := (locator_eval_zero (T.erase t₀) t).mpr (Finset.mem_erase.mpr ⟨htEq, ht⟩)
      simp [htEq, L, hl, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
  · have hn : ¬(t = t₀ ∧ j = a) := fun h => hj (by omega)
    rw [if_neg hn]
    apply coeff_mul_binary_pow_multiple
    · exact natDegree_comp_le.trans_lt (by
        rw [natDegree_X_add_C, mul_one]
        exact selector_low_degree T ht₀ a hsize)
    · rw [coeff_zero_eq_eval_zero]
      by_cases htEq : t = t₀
      · subst t
        simp [B, eval_comp, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
      · have hl := (locator_eval_zero (T.erase t₀) t).mpr (Finset.mem_erase.mpr ⟨htEq, ht⟩)
        simp [B, L, eval_comp, hl]
    · exact Nat.pow_dvd_pow 2 (Nat.le_of_not_gt hj)

end DG29.TraceKernel
