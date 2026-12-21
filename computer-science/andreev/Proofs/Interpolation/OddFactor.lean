import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain

open Polynomial

namespace Andreev.Signs

/-- A nonzero polynomial that is not a scalar times a square has an
irreducible factor of odd multiplicity. -/
theorem odd_factor {K : Type} [Field K] (H : K[X]) (hne : H ≠ 0)
    (bad : ¬∃ (c : K) (G : K[X]), c ≠ 0 ∧ H = C c * G ^ 2) :
    ∃ P : K[X], Irreducible P ∧ ∃ (m : ℕ) (Q : K[X]), Odd m ∧ H = P ^ m * Q ∧ ¬ P ∣ Q := by
  classical
  have hex : ∃ p : Associates K[X], Irreducible p ∧ Odd (p.count (Associates.mk H).factors) := by
    by_contra hn
    obtain ⟨g, hg⟩ := Associates.is_pow_of_dvd_count
      (Associates.mk_ne_zero.mpr hne) (k := 2) (fun p hp => by
        by_contra he
        exact hn ⟨p, hp, Nat.odd_iff_not_even.mpr (he ∘ Even.two_dvd)⟩)
    obtain ⟨G, rfl⟩ := Associates.mk_surjective g
    rw [← Associates.mk_pow] at hg
    obtain ⟨u, hu⟩ := (Associates.mk_eq_mk_iff_associated.mp hg).symm
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    exact bad ⟨c, G, hc.ne_zero, by rw [hcu, mul_comm, hu]⟩
  obtain ⟨p, hp, hodd⟩ := hex
  obtain ⟨P, rfl⟩ := Associates.mk_surjective p
  have hP := Associates.irreducible_mk.mp hp
  obtain ⟨m, Q, hnd, hmul⟩ := WfDvdMonoid.max_power_factor hne hP
  have hQ : Q ≠ 0 := by
    intro hz
    exact hne (by simp [hmul, hz])
  have hzero : (Associates.mk P).count (Associates.mk Q).factors = 0 :=
    not_ne_iff.mp (mt (Associates.count_ne_zero_iff_dvd hQ hP).mp hnd)
  have hcount : (Associates.mk P).count (Associates.mk H).factors = m := by
    rw [hmul]
    change (Associates.mk P).count ((Associates.mk (P ^ m)) * Associates.mk Q).factors = m
    rw [Associates.mk_pow, Associates.count_mul (pow_ne_zero _ hp.ne_zero)
      (Associates.mk_ne_zero.mpr hQ) hp, Associates.count_pow hp.ne_zero hp,
      Associates.count_self hp, hzero, mul_one, add_zero]
  exact ⟨P, hP, m, Q, hcount ▸ hodd, hmul, hnd⟩

end Andreev.Signs

#print axioms Andreev.Signs.odd_factor
