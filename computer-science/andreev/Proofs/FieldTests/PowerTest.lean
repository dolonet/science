import PowerKernel
import PowerParams
import PowerRoots
import PowerCount

/-! Lemma 8. Successes are witnessed nonzero r-th powers.
The conclusion is an equality in K[X]. -/

open Polynomial Andreev.PowerJets

namespace Andreev.PowerTest

variable {K : Type*} [Field K] [Fintype K]

/-- A set of successes at least as large as the real threshold forces
a polynomial r-th power. The auxiliary pair is constructed inside the proof. -/
theorem power_of_many_values (H : K[X]) (S : Finset K) {r c d : ℕ}
    (hr : 2 ≤ r) (hdiv : r ∣ Fintype.card K - 1) (hc : 0 < c) (hd : d = r * c)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card K))
    (hdeg : H.natDegree ≤ d)
    (hsize : (Fintype.card K : ℝ) / 2 + 2 * d * Real.sqrt (Fintype.card K) ≤ S.card)
    (hs : ∀ t ∈ S, ∃ v : K, v ≠ 0 ∧ H.eval t = v ^ r) :
    ∃ G : K[X], H = G ^ r := by
  by_cases hH : H = 0
  · exact ⟨0, by rw [hH, zero_pow (by omega : r ≠ 0)]⟩
  let Q := Fintype.card K
  let n := (Q - 1) / r
  have hQ : 0 < Q := Fintype.card_pos
  have he : r * n = Q - 1 := Nat.mul_div_cancel' hdiv
  have hexp : r * n + 1 = Q := by omega
  obtain ⟨m, b, hb, hm, heven, hmq, hcount, hwindow, ht, hforce⟩ :=
    exists_power_test_parameters hr hc hd hsmall hsize
  obtain ⟨A, B, hpair, hAx, hBx, hAt, hBt, hjet⟩ :=
    exists_nonzero_powerJet_kernel H n hH hdeg hb hm heven hcount
  have hbq : b < Fintype.card K :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right b (show 1 ≤ r by omega))
      ((Nat.le_add_right _ _).trans_lt hwindow)
  have haux := auxiliary_degree hexp hd hm hdeg (hAx.trans hbq) (hBx.trans hbq) hAt hBt
  refine polynomial_power_of_auxiliary_zero (by omega : r ≠ 0) hexp hAx hBx hdeg
    hwindow hpair ((hAt _).trans_le ht) hs (zero_of_many_orders (haux.trans_le hforce) ?_)
  intro x hx
  obtain ⟨v, hv, heval⟩ := hs x hx
  refine powerJet_root_multiplicity A B H x n m hmq ?_ ?_ hjet
  · rw [heval, ← pow_mul, he]
    exact FiniteField.pow_card_sub_one_eq_one v hv
  · rw [heval]
    exact pow_ne_zero r hv

/-- Lemma 8 in its strict form, valid also for any subset of the successes. -/
theorem power_test (H : K[X]) (S : Finset K) {r c d : ℕ}
    (hr : 2 ≤ r) (hdiv : r ∣ Fintype.card K - 1) (hc : 0 < c) (hd : d = r * c)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card K))
    (hdeg : H.natDegree ≤ d)
    (hs : ∀ t ∈ S, ∃ v : K, v ≠ 0 ∧ H.eval t = v ^ r)
    (hnot : ¬∃ G : K[X], H = G ^ r) :
    (S.card : ℝ) < (Fintype.card K : ℝ) / 2 + 2 * d * Real.sqrt (Fintype.card K) :=
  lt_of_not_ge fun h => hnot (power_of_many_values H S hr hdiv hc hd hsmall hdeg h hs)

#print axioms power_of_many_values
#print axioms power_test

end Andreev.PowerTest
