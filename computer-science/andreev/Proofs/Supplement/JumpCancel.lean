import JumpExtra

namespace Andreev.Trace.Jump

open Polynomial Andreev.Bit

variable {K : Type} [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]

theorem add_preserves_retained {M C P : K[X]} {U : Finset K}
    (hq : Fintype.card K = p^h) (hP : Pass p h C (M*P)) (a : K) :
    ∀ x ∈ U, (P + extra p M C a).eval x ∈ linearAllowed p h C M x := by
  have tr_add (v w : K) : tr p h (v+w) = tr p h v + tr p h w := by
    simp only [tr, add_pow_char_pow K (p := p), Finset.sum_add_distrib]
  intro x _ hx
  have hpx := hP x hx
  have hax := extra_pass hq M C a x hx
  rw [eval_mul] at hpx hax
  change tr p h (M.eval x * (P + extra p M C a).eval x / C.eval x ^ p) = 0
  rw [eval_add, mul_add, add_div, tr_add, hpx, hax, add_zero]

theorem cancel_real {M C P : K[X]} {U : Finset K} {D : ℕ}
    (hq : Fintype.card K = p^h) (hC : C.Monic) (hm : M.natDegree < C.natDegree)
    (hD : D+1 = (p-1)*C.natDegree) (hpdeg : P.natDegree ≤ D+1)
    (hU : ∀ x ∈ U, P.eval x ∈ linearAllowed p h C M x)
    (retained : ∀ Q : K[X], Q.natDegree ≤ D →
      (∀ x ∈ U, Q.eval x ∈ linearAllowed p h C M x) → Pass p h C (M*Q)) :
    let a := -P.coeff (D+1)
    (P-extra p M C a).natDegree ≤ D ∧ Pass p h C (M*(P-extra p M C a)) := by
  intro a
  let Q := P-extra p M C a
  have hdeg : Q.natDegree ≤ D+1 := by
    change (P - extra p M C a).natDegree ≤ D+1
    refine (natDegree_sub_le _ _).trans (max_le hpdeg ?_)
    rw [hD]
    exact extra_degree hm.le a
  have hcoef : Q.coeff (D+1) = 0 := by
    have hc := extra_coeff (Fact.out : p.Prime).one_lt hC hm a
    rw [← hD] at hc
    simp [Q, hc, a]
  have hlow : Q.natDegree ≤ D := by
    by_contra hn
    have heq : Q.natDegree = D+1 := by omega
    by_cases hz : Q = 0
    · simp [hz] at heq
    · apply (leadingCoeff_ne_zero.mpr hz)
      simpa only [← coeff_natDegree, heq] using hcoef
  refine ⟨hlow, retained _ hlow ?_⟩
  intro x hx hxC
  have hxa := extra_pass hq M C a x hxC
  rw [eval_mul] at hxa
  have hxP := hU x hx hxC
  change tr p h (M.eval x * Q.eval x / C.eval x ^ p) = 0
  rw [show Q.eval x = P.eval x - (extra p M C a).eval x from eval_sub _ _ _,
    mul_sub, sub_div, tr_sub, hxP, hxa, sub_self]

theorem cancel_on_kept_rows {M C : K[X]} {D : ℕ}
    (hq : Fintype.card K = p^h) (hC : C.Monic) (hm : M.natDegree < C.natDegree)
    (hD : D+1 = (p-1)*C.natDegree) :
    ∃ U : Finset K, U.card ≤ h * (D+1) ∧
      ∀ P : K[X], P.natDegree ≤ D+1 →
        (∀ x ∈ U, P.eval x ∈ linearAllowed p h C M x) →
        let a := -P.coeff (D+1)
        (P-extra p M C a).natDegree ≤ D ∧ Pass p h C (M*(P-extra p M C a)) := by
  obtain ⟨U, hU, htest⟩ := keep_tests hq C M D
  refine ⟨U, hU, fun P hP hPass => cancel_real hq hC hm hD hP hPass ?_⟩
  intro Q hd hQ
  exact (htest Q hd).mpr fun x hx hxC => hQ x hx hxC

theorem padded_top (roots : Finset K) {P : K[X]} {D k : ℕ}
    (cap : k = roots.card + D) (hP : P.natDegree ≤ D+1) :
    (rootProduct roots * P).coeff (k+1) = P.coeff (D+1) := by
  have hd := natDegree_rootProduct roots
  have hm : (rootProduct roots).Monic := by
    unfold rootProduct
    exact monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  rw [cap, Nat.add_assoc, coeff_mul_of_natDegree_le (le_of_eq hd) hP,
    ← hd, coeff_natDegree, hm.leadingCoeff, one_mul]

end Andreev.Trace.Jump

#print axioms Andreev.Trace.Jump.add_preserves_retained
#print axioms Andreev.Trace.Jump.cancel_real
#print axioms Andreev.Trace.Jump.cancel_on_kept_rows
#print axioms Andreev.Trace.Jump.padded_top
