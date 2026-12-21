import Rotate
import SplitBlock
import BlockDegree

namespace Andreev.Trace

open Polynomial

variable {K : Type} [Field K] [Fintype K] {p t u : ℕ} [Fact p.Prime] [CharP K p]

private theorem leading_residue {a c P d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hb : c + d ≤ P) (h : a + d = P*c) : c ≤ a % P := by
  have he : a = (P-d) + (c-1) * P := by
    have H : (c-1) * P + P = P*c := by
      rw [← Nat.succ_mul, show (c-1).succ = c by omega, Nat.mul_comm]
    omega
  rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two blocks of the trace cannot cancel the top coefficient of a nonzero
low-degree remainder. No restriction on the roots of C is needed. -/
theorem no_remainder {C R : K[X]} (hq : Fintype.card K = p^(t+u)) (ht : 0 < t)
    (hu : 0 < u) (hc : 0 < C.natDegree) (ha : p*C.natDegree ≤ p^t)
    (hb : C.natDegree ≤ p^u) (hd : R.natDegree < (p-1)*C.natDegree)
    (h : Pass p (t+u) C R) : R = 0 := by
  by_contra hr
  let d := (p-1)*C.natDegree - R.natDegree
  have hdpos : 0 < d := Nat.sub_pos_of_lt hd
  have he : R.natDegree + d = (p-1)*C.natDegree := Nat.add_sub_of_le hd.le
  have hp := (Fact.out : p.Prime).pos
  have hsum : C.natDegree + d ≤ p^t := by
    have hm : (p-1)*C.natDegree + C.natDegree = p*C.natDegree := by
      rw [← Nat.succ_mul, show (p-1).succ = p by omega]
    omega
  obtain ⟨hne,hdeg⟩ := block_degree ht hc hr hdpos he
  obtain ⟨_,hdeg'⟩ := block_degree hu hc hr hdpos he
  have heq : Fintype.card K = p^t * p^u := hq.trans (pow_add _ _ _)
  have hV : (block p u C R).natDegree < C.natDegree * p^u := by
    rw [Nat.mul_comm]; omega
  obtain ⟨W,hw,hev,hcoeff⟩ := rotate (block p u C R) (pow_pos hp _) heq hc (by omega) hV
  have hU : (block p t C R).natDegree < Fintype.card K := by
    rw [heq]
    exact lt_of_lt_of_le (by omega : (block p t C R).natDegree < p^t*C.natDegree)
      (Nat.mul_le_mul_left _ hb)
  have hz : block p t C R + W = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := K))
    · intro x
      rw [id_eq, eval_add, hev]
      exact split_block hq h x
    · exact (natDegree_add_le _ _).trans_lt (max_lt hU hw)
  have hl := congrArg (fun F : K[X] => F.coeff (block p t C R).natDegree) hz
  simp only [coeff_add, hcoeff _ (leading_residue hc hdpos hsum hdeg), add_zero,
    coeff_zero, coeff_natDegree] at hl
  exact (leadingCoeff_ne_zero.mpr hne) hl

#print axioms no_remainder

end Andreev.Trace
