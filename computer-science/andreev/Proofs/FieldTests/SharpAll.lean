import SharpBounds
import SharpPass
import SharpNumer
import SharpPole
import SharpScale

namespace Andreev.Trace.Sharp

open Polynomial

variable {K : Type} [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]

/-- At the first excluded degree one example survives every nonzero
polynomial multiplier, even a multiplier with a zero at the pole. -/
theorem first_excluded (hq : Fintype.card K = p^h) (hh : 2 ≤ h) :
    let c := p^((h-1)/2) + 1
    ∃ N : K[X], ∀ D : K[X], D ≠ 0 →
      (D^p*N).natDegree < p*(D*X^c).natDegree ∧
      Pass p h (D*X^c) (D^p*N) ∧ ∀ G, D^p*N ≠ delta p (D*X^c) G := by
  intro c
  have hp := (Fact.out : p.Prime).one_lt
  let P := p ^ ((h+1)/2)
  let B := p ^ (h/2)
  obtain ⟨hpP,hP,hBP,hB,hpc,hpc'⟩ := powers hp hh
  obtain ⟨a,ha⟩ := moved hpP (hP.trans_eq hq.symm)
  have han : a ≠ 0 := by
    intro hz
    exact ha (by rw [hz,zero_pow (by omega : P ≠ 0)])
  let m := p*c - (B+1)
  have hm : m+(B+1) = p*c := Nat.sub_add_cancel hpc'
  have hn : (p-1)+(P+1) = p*c := hpc
  have hnle : p-1 ≤ m := by omega
  have hml : m < p*c := by omega
  let N := C (a^P)*X^(p-1) - C a*X^m
  obtain ⟨h0,ord,deg⟩ := numerator hnle hml ha (pow_ne_zero P han)
  have ht : Pass p h (X^c) N := passes hq rfl hBP hn hm a
  have hd : N.natDegree < p*(X^c : K[X]).natDegree := by rw [natDegree_X_pow]; exact deg
  refine ⟨N,fun D hD => ?_⟩
  obtain ⟨hc,hnz,deg',test,ordN,ordC⟩ := scale (pow_ne_zero c X_ne_zero) h0 hd ht D hD
  refine ⟨deg',test,fun G he => ?_⟩
  rw [ord] at ordN
  have hxord : (X^c : K[X]).rootMultiplicity 0 = c := by
    rw [rootMultiplicity_eq_natTrailingDegree',natTrailingDegree_X_pow]
  rw [hxord] at ordC
  have lt : (D^p*N).rootMultiplicity 0 < p*(D*X^c).rootMultiplicity 0 := by
    rw [ordN,ordC,Nat.mul_add]
    omega
  have hdiv := obstruction hp hnz lt hc he
  rw [ordN, Nat.dvd_add_right (dvd_mul_right p _)] at hdiv
  exact (not_le_of_gt (show p-1 < p by omega)) (Nat.le_of_dvd (by omega) hdiv)

/-- The sufficient degree bound for the complete trace test is sharp
uniformly in the denominator, in every finite extension of degree ≥ 2. -/
theorem every_degree (hq : Fintype.card K = p^h) (hh : 2 ≤ h)
    {c : ℕ} (hc : p^((h-1)/2) < c) :
    ∃ N : K[X], N.natDegree < p*c ∧ Pass p h (X^c) N ∧
      ∀ G, N ≠ delta p (X^c) G := by
  let b := p^((h-1)/2) + 1
  obtain ⟨N,hN⟩ := first_excluded hq hh
  have h := hN (X^(c-b)) (pow_ne_zero _ X_ne_zero)
  rw [← pow_add, Nat.sub_add_cancel (show b ≤ c from hc), natDegree_X_pow] at h
  exact ⟨_,h⟩

#print axioms Andreev.Trace.Sharp.first_excluded
#print axioms Andreev.Trace.Sharp.every_degree

end Andreev.Trace.Sharp
