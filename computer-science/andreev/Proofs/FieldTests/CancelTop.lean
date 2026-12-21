import CompleteDefs

namespace Andreev.Trace

open Polynomial

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem delta_term_degrees (C G : K[X]) (hg : G ≠ 0)
    (hd : G.natDegree < C.natDegree) :
    (C^(p-1)*G).natDegree = (p-1)*C.natDegree + G.natDegree ∧
    (G^p).natDegree < (C^(p-1)*G).natDegree := by
  have hc : C ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hp : p.Prime := Fact.out
  have hpred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hsplit : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hproduct : (C^(p-1)*G).natDegree = (p-1)*C.natDegree + G.natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hc) hg, Polynomial.natDegree_pow]
  refine ⟨hproduct, ?_⟩
  rw [hproduct, Polynomial.natDegree_pow]
  calc
    p * G.natDegree = (p - 1) * G.natDegree + G.natDegree := by
      conv_lhs => rw [← hsplit]
      rw [Nat.add_mul, Nat.one_mul]
    _ < (p - 1) * C.natDegree + G.natDegree :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hd hpred) _

theorem delta_degree (C G : K[X]) (hg : G ≠ 0) (hd : G.natDegree < C.natDegree) :
    (delta p C G).natDegree = (p-1)*C.natDegree + G.natDegree := by
  obtain ⟨hproduct, hlt⟩ := delta_term_degrees (p := p) C G hg hd
  rw [delta, natDegree_sub_eq_right_of_natDegree_lt hlt, hproduct]

private theorem delta_leadingCoeff (C G : K[X]) (hg : G ≠ 0)
    (hd : G.natDegree < C.natDegree) :
    (delta p C G).leadingCoeff = -(C.leadingCoeff^(p-1) * G.leadingCoeff) := by
  have hlt := (delta_term_degrees (p := p) C G hg hd).2
  rw [delta, leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt),
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow]

theorem delta_sub (C G H : K[X]) : delta p C (G-H) = delta p C G - delta p C H := by
  simp only [delta, sub_pow_char, mul_sub]
  abel

private theorem delta_add (C G H : K[X]) :
    delta p C (G + H) = delta p C G + delta p C H := by
  have heq := delta_sub (p := p) C (G + H) H
  rw [add_sub_cancel_right] at heq
  exact eq_add_of_sub_eq heq.symm

theorem cancel_top (C N : K[X]) (hc : 0 < C.natDegree)
    (hn : N.natDegree < p * C.natDegree) :
    ∃ G : K[X], G.natDegree < C.natDegree ∧
      (N - delta p C G).natDegree < (p-1)*C.natDegree := by
  have hp : p.Prime := Fact.out
  have hpred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hsplit : (p-1)*C.natDegree + C.natDegree = p * C.natDegree := by
    calc
      (p-1)*C.natDegree + C.natDegree = (p-1)*C.natDegree + 1*C.natDegree := by simp
      _ = p * C.natDegree := by rw [← Nat.add_mul, Nat.sub_add_cancel hp.one_lt.le]
  have hcut : 0 < (p-1)*C.natDegree := Nat.mul_pos hpred hc
  have hC : C ≠ 0 := by
    intro hz
    simp [hz] at hc
  generalize hd : N.natDegree = d
  induction d using Nat.strong_induction_on generalizing N with
  | h d ih =>
    by_cases hbelow : N.natDegree < (p-1)*C.natDegree
    · refine ⟨0, by simpa using hc, ?_⟩
      simpa [delta, hp.ne_zero] using hbelow
    have hpos : 0 < N.natDegree := lt_of_lt_of_le hcut (Nat.le_of_not_gt hbelow)
    have hN : N ≠ 0 := by
      intro hz
      simp [hz] at hpos
    let j := N.natDegree - (p-1)*C.natDegree
    have hjd : (p-1)*C.natDegree + j = N.natDegree :=
      Nat.add_sub_of_le (Nat.le_of_not_gt hbelow)
    have hj : j < C.natDegree := by omega
    let a := -N.leadingCoeff / C.leadingCoeff^(p-1)
    have hlcC : C.leadingCoeff^(p-1) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.mpr hC)
    have ha : a ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hN)) hlcC
    let M : K[X] := Polynomial.C a * X^j
    have hM : M ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
    have hMd : M.natDegree = j := natDegree_C_mul_X_pow j a ha
    have hMsmall : M.natDegree < C.natDegree := hMd ▸ hj
    have hLdeg : (delta p C M).natDegree = N.natDegree := by
      rw [delta_degree C M hM hMsmall, hMd, hjd]
    have hL : delta p C M ≠ 0 := by
      intro hz
      simp [hz] at hLdeg
      omega
    have hLlc : (delta p C M).leadingCoeff = N.leadingCoeff := by
      rw [delta_leadingCoeff C M hM hMsmall]
      change -(C.leadingCoeff^(p-1) * (Polynomial.C a * X^j).leadingCoeff) = _
      rw [leadingCoeff_C_mul_X_pow]
      dsimp only [a]
      rw [mul_comm, div_mul_cancel₀ _ hlcC, neg_neg]
    let R := N - delta p C M
    have hR : R.natDegree < N.natDegree := by
      by_cases hr : R = 0
      · simpa [hr] using hpos
      · have heq : N.degree = (delta p C M).degree := by
          rw [degree_eq_natDegree hN, degree_eq_natDegree hL, hLdeg]
        exact natDegree_lt_natDegree hr (degree_sub_lt heq hN hLlc.symm)
    obtain ⟨H, hH, hRsmall⟩ := ih R.natDegree (hd ▸ hR) R (hR.trans hn) rfl
    refine ⟨M + H, (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨hMsmall, hH⟩), ?_⟩
    rw [delta_add, ← sub_sub]
    exact hRsmall

#print axioms delta_degree
#print axioms delta_sub
#print axioms cancel_top

end Andreev.Trace
