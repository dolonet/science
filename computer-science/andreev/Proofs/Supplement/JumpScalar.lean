import JumpRank
import SplitBlock
import PowerDescent

namespace Andreev.Trace.Jump

open Polynomial Finset
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] {p h : ℕ}
  [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]

private theorem trace_has_nonzero_value (hq : Fintype.card K = p ^ h) (hh : 0 < h) :
    ∃ z : K, tr p h z ≠ 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  let T : K[X] := ∑ j ∈ range h, X ^ (p ^ j)
  have hc : T.coeff 1 = 1 := by
    dsimp only [T]
    rw [finset_sum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr hh)]
    · simp
    · intro j _ hj
      simp [coeff_X_pow, (Nat.one_lt_pow hj hp).ne]
  have hd : T.natDegree < Fintype.card K := by
    rw [hq]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_)
      (pow_lt_pow_right hp (show h - 1 < h by omega))
    intro j hj
    rw [natDegree_X_pow]
    have := mem_range.mp hj
    exact pow_le_pow_right (by omega) (by omega)
  obtain ⟨z, hz⟩ := T.exists_eval_ne_zero_of_natDegree_lt_card
    (fun hz => by rw [hz, coeff_zero] at hc; exact zero_ne_one hc)
    (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hd)
  exact ⟨z, by simpa only [T, eval_finset_sum, eval_pow, eval_X, tr] using hz⟩

/-- The absolute trace takes values in the prime field and reaches every element of it. -/
theorem trace_onto (hq : Fintype.card K = p ^ h) (hh : 0 < h) :
    (∀ y : K, ∃ a : ZMod p, algebraMap (ZMod p) K a = tr p h y) ∧
    (∀ a : ZMod p, ∃ y : K, tr p h y = algebraMap (ZMod p) K a) := by
  let ι := algebraMap (ZMod p) K
  have lands (y : K) : ∃ a : ZMod p, ι a = tr p h y := by
    apply Andreev.PowerDescent.exists_preimage_of_pow_card_eq ι
    rw [ZMod.card]
    have hz := tr_pow_sub hq y
    rw [tr_sub, sub_eq_zero] at hz
    simpa only [tr, sum_pow_char, ← pow_mul, Nat.mul_comm p] using hz
  obtain ⟨z, hz⟩ := trace_has_nonzero_value (K := K) hq hh
  obtain ⟨b, hb⟩ := lands z
  have hb₀ : b ≠ 0 := by
    intro he
    rw [he, map_zero] at hb
    exact hz hb.symm
  refine ⟨lands, fun a => ⟨ι (a / b) * z, ?_⟩⟩
  have scale (c : ZMod p) : tr p h (ι c * z) = ι c * tr p h z := by
    simp only [tr, mul_pow, ← map_pow, ZMod.pow_card_pow, Finset.mul_sum]
  rw [scale, ← hb, ← map_mul, div_mul_cancel₀ _ hb₀]

#print axioms Andreev.Trace.Jump.trace_onto

end Andreev.Trace.Jump
