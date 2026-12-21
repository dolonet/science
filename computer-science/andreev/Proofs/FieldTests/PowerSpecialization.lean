import PowerSubstitution
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Final algebraic step of the power test (Lemma 8)

The input is the vanishing auxiliary polynomial Ψ. The algebraic argument
restores the identity in the two free variables, then uses a finite set of
successes and a T-degree bound to conclude that H is a polynomial rth power.
-/

open Polynomial UniqueFactorizationMonoid

namespace Andreev.PowerTest

variable {K : Type*} [Field K]

/-- Evaluation of the coefficient polynomials at t, keeping the outer X free. -/
noncomputable def specializeT (t : K) : Polynomial (Polynomial K) →+* Polynomial K :=
  mapRingHom (evalRingHom t)

@[simp] theorem specializeT_C (t : K) (H : Polynomial K) :
    specializeT t (C H) = C (H.eval t) := by
  simp [specializeT]

@[simp] theorem specializeT_map_C (t : K) (H : Polynomial K) :
    specializeT t (H.map (C : K →+* Polynomial K)) = H := by
  change (H.map (C : K →+* Polynomial K)).map (evalRingHom t) = H
  rw [map_map]
  have h : (evalRingHom t).comp (C : K →+* Polynomial K) = RingHom.id K := by
    ext x
    simp
  rw [h, map_id]

@[simp] theorem substPower_map_C (Q : ℕ) (H : Polynomial K) :
    substPower Q (H.map (C : K →+* Polynomial K)) = H := by
  change (H.map (C : K →+* Polynomial K)).eval₂ (expand K Q).toRingHom X = H
  rw [eval₂_map]
  have h : (expand K Q).toRingHom.comp (C : K →+* Polynomial K) =
      (C : K →+* Polynomial K) := by
    exact RingHom.ext fun x => expand_C Q x
  rw [h, eval₂_C_X]

/-- From Ψ = 0 to the identity with T independent of X.
The degree hypotheses bound X only. -/
theorem power_identity_of_auxiliary_zero [Fintype K] {r n b d : ℕ}
    {A B : Polynomial (Polynomial K)} {H : Polynomial K}
    (hexp : r * n + 1 = Fintype.card K)
    (hA : A.natDegree < b) (hB : B.natDegree < b) (hH : H.natDegree ≤ d)
    (hwindow : r * b + d < Fintype.card K)
    (haux : substPower (Fintype.card K) A +
      substPower (Fintype.card K) B * H ^ n = 0) :
    (-A) ^ r * H.map (C : K →+* Polynomial K) = B ^ r * C H := by
  have hleft : ((-A) ^ r * H.map (C : K →+* Polynomial K)).natDegree <
      Fintype.card K := by
    refine (natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)).trans_lt hwindow
    · exact natDegree_pow_le_of_le r (by simpa using hA.le)
    · exact (natDegree_map_le _ _).trans hH
  have hright : (B ^ r * C H).natDegree < Fintype.card K := by
    refine (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le r hB.le) ?_)).trans_lt
      hwindow
    simpa only [natDegree_C] using (Nat.zero_le d)
  apply substPower_inj hleft hright
  simp only [map_mul, map_pow, map_neg, substPower_map_C, substPower_C, FiniteField.expand_card]
  have hg := congrArg (fun P : Polynomial K => P ^ r * H) (neg_eq_iff_add_eq_zero.mpr haux)
  change (-substPower (Fintype.card K) A) ^ r * H =
    (substPower (Fintype.card K) B * H ^ n) ^ r * H at hg
  rw [mul_pow, mul_assoc, ← pow_mul, ← pow_succ, Nat.mul_comm n r, hexp] at hg
  exact hg

/-- A nonzero leading X-coefficient has some non-root among more points
than its T-degree. -/
theorem exists_nonzero_specialization {A : Polynomial (Polynomial K)} (hA : A ≠ 0)
    {s : Finset K} (hT : A.leadingCoeff.natDegree < s.card) :
    ∃ t ∈ s, specializeT t A ≠ 0 := by
  classical
  by_contra! h
  have hsubset : s ⊆ A.leadingCoeff.roots.toFinset := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots ((leadingCoeff_ne_zero).2 hA)).2
    have hc := congrArg (fun P : Polynomial K => P.coeff A.natDegree) (h t ht)
    change (A.map (evalRingHom t)).coeff A.natDegree = (0 : Polynomial K).coeff _ at hc
    rw [coeff_map, coeff_zero] at hc
    exact hc
  exact hT.not_le <| (Finset.card_mono hsubset).trans <|
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

/-- The quotient at a success is a polynomial. The multiplicity argument
generalizes the square case in `formal/SignedRecovery.lean`. -/
theorem polynomial_power_of_identity {r : ℕ} (hr : r ≠ 0)
    {A B : Polynomial (Polynomial K)} {H : Polynomial K}
    (hpair : A ≠ 0 ∨ B ≠ 0) {s : Finset K}
    (hT : A.leadingCoeff.natDegree < s.card)
    (hs : ∀ t ∈ s, ∃ v : K, v ≠ 0 ∧ H.eval t = v ^ r)
    (heq : (-A) ^ r * H.map (C : K →+* Polynomial K) = B ^ r * C H) :
    ∃ G : Polynomial K, H = G ^ r := by
  have hH : H ≠ 0 := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hT)
    obtain ⟨v, hv, heval⟩ := hs t ht
    intro h
    exact (pow_ne_zero _ hv) (by simpa [h] using heval.symm)
  have hA : A ≠ 0 := by
    intro hAz
    have hB := hpair.resolve_left (fun hn => hn hAz)
    have hright : B ^ r * C H ≠ 0 := mul_ne_zero (pow_ne_zero _ hB) (C_ne_zero.mpr hH)
    apply hright
    rw [← heq, hAz, neg_zero, zero_pow hr, zero_mul]
  obtain ⟨t, ht, htA⟩ := exists_nonzero_specialization hA hT
  obtain ⟨v, _, htv⟩ := hs t ht
  have hspec := congrArg (specializeT t) heq
  simp only [map_mul, map_pow, map_neg, specializeT_map_C, specializeT_C,
    htv, C_pow, ← mul_pow] at hspec
  have hden := neg_ne_zero.mpr htA
  have hnum : specializeT t B * C v ≠ 0 := by
    intro hn
    rw [hn, zero_pow hr] at hspec
    exact mul_ne_zero (pow_ne_zero _ hden) hH hspec
  have hdvd : (-specializeT t A) ^ r ∣ (specializeT t B * C v) ^ r := ⟨H, hspec.symm⟩
  classical
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero r hden) (pow_ne_zero r hnum)).mp hdvd
  simp only [normalizedFactors_pow, Multiset.le_iff_count, Multiset.count_nsmul] at hle
  have hbase := Multiset.le_iff_count.mpr fun a =>
    Nat.le_of_mul_le_mul_left (hle a) (Nat.pos_of_ne_zero hr)
  obtain ⟨G, hG⟩ := (dvd_iff_normalizedFactors_le_normalizedFactors hden hnum).mpr hbase
  rw [hG, mul_pow] at hspec
  exact ⟨G, mul_left_cancel₀ (pow_ne_zero _ hden) hspec⟩


/-- The final implication of Lemma 8. The construction and vanishing of Ψ
supply `hpair` and `haux` as inputs, along with the degree bounds. -/
theorem polynomial_power_of_auxiliary_zero [Fintype K] {r n b d : ℕ}
    {A B : Polynomial (Polynomial K)} {H : Polynomial K}
    (hr : r ≠ 0) (hexp : r * n + 1 = Fintype.card K)
    (hA : A.natDegree < b) (hB : B.natDegree < b) (hH : H.natDegree ≤ d)
    (hwindow : r * b + d < Fintype.card K)
    (hpair : A ≠ 0 ∨ B ≠ 0) {s : Finset K}
    (hT : A.leadingCoeff.natDegree < s.card)
    (hs : ∀ t ∈ s, ∃ v : K, v ≠ 0 ∧ H.eval t = v ^ r)
    (haux : substPower (Fintype.card K) A +
      substPower (Fintype.card K) B * H ^ n = 0) :
    ∃ G : Polynomial K, H = G ^ r :=
  polynomial_power_of_identity hr hpair hT hs
    (power_identity_of_auxiliary_zero hexp hA hB hH hwindow haux)

end Andreev.PowerTest

#print axioms Andreev.PowerTest.power_identity_of_auxiliary_zero
#print axioms Andreev.PowerTest.exists_nonzero_specialization
#print axioms Andreev.PowerTest.polynomial_power_of_identity
#print axioms Andreev.PowerTest.polynomial_power_of_auxiliary_zero
