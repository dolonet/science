import TraceKernelBase
import Mathlib.FieldTheory.Finite.Basic

open Polynomial
open scoped BigOperators Classical

namespace DG29.TraceKernel

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

local instance sumsFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The absolute trace, written in the ambient field. -/
noncomputable def traceValue (d : ℕ) (u : K) : K :=
  ∑ j ∈ Finset.range d, u ^ (2 ^ j)

theorem traceValue_add (d : ℕ) (u v : K) :
    traceValue d (u + v) = traceValue d u + traceValue d v := by
  simp only [traceValue, add_pow_char_pow K (p := 2), Finset.sum_add_distrib]

theorem traceValue_artinSchreier {d : ℕ} (hK : Fintype.card K = 2 ^ d) (u : K) :
    traceValue d (u ^ 2 + u) = 0 := by
  rw [traceValue_add]
  have hshift (D : ℕ) :
      traceValue D (u ^ 2) + u = traceValue D u + u ^ (2 ^ D) := by
    induction D with
    | zero => simp [traceValue]
    | succ D ih =>
      simp only [traceValue, Finset.sum_range_succ] at ih ⊢
      rw [← pow_mul, mul_comm 2, ← pow_succ]
      linear_combination ih
  have heq : traceValue d (u ^ 2) = traceValue d u := by
    apply add_right_cancel (b := u)
    simpa [← hK, FiniteField.pow_card] using hshift d
  rw [heq, ← two_mul]
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [htwo, zero_mul]

/-- The Frobenius sum lies in the copy of the binary field inside `K`. -/
theorem traceValue_bit {d : ℕ} (hK : Fintype.card K = 2 ^ d) (u : K) :
    traceValue d u = 0 ∨ traceValue d u = 1 := by
  have hs : traceValue d (u ^ 2) = traceValue d u ^ 2 := by
    change (∑ j ∈ Finset.range d, (u ^ 2) ^ (2 ^ j)) = _
    change _ = frobenius K 2 (∑ j ∈ Finset.range d, u ^ (2 ^ j))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [frobenius_def, ← pow_mul, ← pow_mul, mul_comm 2]
  have h := traceValue_artinSchreier hK u
  rw [traceValue_add, hs] at h
  have hf : traceValue d u * (traceValue d u - 1) = 0 := by
    rw [CharTwo.sub_eq_add, mul_add, ← pow_two, mul_one]
    exact h
  exact (mul_eq_zero.mp hf).imp id sub_eq_zero.mp

theorem traceValue_sum {ι : Type*} (d : ℕ) (s : Finset ι) (u : ι → K) :
    traceValue d (∑ i ∈ s, u i) = ∑ i ∈ s, traceValue d (u i) := by
  simp only [traceValue, ← iterateFrobenius_def (R := K) 2, map_sum]
  exact Finset.sum_comm

/-- Orthogonality of two powers on the nonzero elements of a binary field. -/
private theorem sum_pow_div (i k : ℕ) (hi : i < Fintype.card K - 1)
    (hk : k < Fintype.card K - 1) :
    (∑ x ∈ (Finset.univ : Finset K).erase 0, x ^ i / x ^ k) = if i = k then 1 else 0 := by
  let S := (Finset.univ : Finset K).erase 0
  have hS (x : K) : x ∈ S ↔ x ≠ 0 := by simp [S]
  have hmoment (j : ℕ) (hj : 0 < j) (hjq : j < Fintype.card K - 1) :
      (∑ x ∈ S, x ^ j) = 0 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset K) (fun x => x ^ j)
      (Finset.mem_univ (0 : K))
    simp only [zero_pow (Nat.ne_of_gt hj), add_zero, FiniteField.sum_pow_lt_card_sub_one K j hjq] at h
    exact h
  change (∑ x ∈ S, x ^ i / x ^ k) = _
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [if_neg (Nat.ne_of_lt hik)]
    have h := hmoment (Fintype.card K - 1 - k + i) (by omega) (by omega)
    rw [← h]
    apply Finset.sum_congr rfl
    intro x hx
    apply (div_eq_iff (pow_ne_zero _ ((hS _).mp hx))).mpr
    rw [← pow_add]
    have he : Fintype.card K - 1 - k + i + k = Fintype.card K - 1 + i := by omega
    rw [he, pow_add, FiniteField.pow_card_sub_one_eq_one x ((hS _).mp hx), one_mul]
  · rw [if_pos rfl]
    calc
      (∑ x ∈ S, x ^ i / x ^ i) = ∑ _x ∈ S, (1 : K) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [div_self (pow_ne_zero i ((hS _).mp hx))]
      _ = 1 := by
        have hn : (Fintype.card K - 1) + 1 = Fintype.card K := by
          have hp : 0 < Fintype.card K := Fintype.card_pos
          omega
        have hc : (↑(Fintype.card K - 1) : K) + 1 = 0 := by
          simpa only [Nat.cast_one] using ((Nat.cast_add (R := K) (Fintype.card K - 1) 1).symm.trans
            ((congrArg (fun n : ℕ => (n : K)) hn).trans (FiniteField.cast_card_eq_zero K)))
        have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
        simp [S, Finset.card_erase_of_mem]
        linear_combination hc - htwo
  · rw [if_neg (Nat.ne_of_gt hki)]
    rw [← hmoment (i - k) (by omega) (by omega)]
    apply Finset.sum_congr rfl
    intro x hx
    apply (div_eq_iff (pow_ne_zero _ ((hS _).mp hx))).mpr
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hki)]

/-- A translated coefficient is the sum of evaluations against an inverse power. -/
theorem evaluation_moment (A : K[X]) (hA : A.natDegree < Fintype.card K - 1)
    (t : K) (k : ℕ) (hk : k < Fintype.card K - 1) :
    (∑ v ∈ (Finset.univ : Finset K).erase t, A.eval v / (v - t) ^ k) =
      (A.comp (X + C t)).coeff k := by
  let B := A.comp (X + C t)
  let N := Fintype.card K - 1
  have hB : B.natDegree < N := by
    exact natDegree_comp_le.trans_lt (by simpa only [natDegree_X_add_C, mul_one] using hA)
  calc
    (∑ v ∈ (Finset.univ : Finset K).erase t, A.eval v / (v - t) ^ k) =
        ∑ w ∈ (Finset.univ : Finset K).erase 0, B.eval w / w ^ k := by
      refine Finset.sum_bij' (fun v _ => v - t) (fun w _ => w + t) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hv).1, Finset.mem_univ _⟩
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hw).1 (add_right_cancel (h.trans (zero_add t).symm)), Finset.mem_univ _⟩
      · intros
        exact sub_add_cancel _ _
      · intros
        exact add_sub_cancel_right _ _
      · intro v _
        simp only [B, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
    _ = ∑ j ∈ Finset.range N, B.coeff j *
        (∑ w ∈ (Finset.univ : Finset K).erase 0, w ^ j / w ^ k) := by
      simp only [eval_eq_sum_range' hB, Finset.sum_div, mul_div_assoc]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = B.coeff k := by
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
      · rw [sum_pow_div k k hk hk, if_pos rfl, mul_one]
      · intro i hi hin
        rw [sum_pow_div i k (Finset.mem_range.mp hi) hk, if_neg hin, mul_zero]

/-- A polynomial vanishing at every pole gives a weighted trace identity. -/
theorem weighted_trace {d : ℕ} {T : Finset K} {b : K → K}
    (hpow : ∀ j ∈ Finset.range d, 2 ^ j < Fintype.card K - 1)
    (hvanish : ∀ v ∉ T, traceValue d (∑ t ∈ T, b t / (v - t)) = 0)
    (A : K[X]) (hA : A.natDegree < Fintype.card K - 1)
    (hAT : ∀ t ∈ T, A.eval t = 0) :
    (∑ t ∈ T, ∑ j ∈ Finset.range d,
      b t ^ (2 ^ j) * (A.comp (X + C t)).coeff (2 ^ j)) = 0 := by
  let outside := (Finset.univ : Finset K) \ T
  have hz : (∑ v ∈ outside, A.eval v * traceValue d (∑ t ∈ T, b t / (v - t))) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [hvanish v (Finset.mem_sdiff.mp hv).2, mul_zero]
  rw [← hz]
  simp only [traceValue_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [traceValue, div_pow, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← evaluation_moment A hA t _ (hpow j hj), Finset.mul_sum]
  trans ∑ v ∈ outside, b t ^ (2 ^ j) * (A.eval v / (v - t) ^ (2 ^ j))
  · symm
    apply Finset.sum_subset
    · intro v hv
      have h := (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_erase.mpr ⟨fun he => h (he.symm ▸ ht), Finset.mem_univ _⟩
    · intro v _ hv
      have hvT : v ∈ T := by
        by_contra hn
        exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
      simp [hAT v hvT]
  · apply Finset.sum_congr rfl
    intro v _
    ring

end DG29.TraceKernel
