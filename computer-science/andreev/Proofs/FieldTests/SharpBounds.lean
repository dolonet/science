import CompleteDefs
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Trace.Sharp

open Polynomial

theorem moved {K : Type} [Field K] [Fintype K] {P : ℕ}
    (hp : 1 < P) (hq : P < Fintype.card K) : ∃ a : K, a ^ P ≠ a := by
  by_contra! h
  have eq : (X : K[X]) ^ P = X := by
    refine eq_of_degrees_lt_of_eval_finset_eq Finset.univ ?_ ?_ ?_
    · simp [degree_X_pow,hq]
    · simp [hp.trans hq]
    · intro a _
      simp [h]
  exact hp.ne' (by simpa using congrArg natDegree eq)

theorem powers {p h : ℕ} (hp : 1 < p) (hh : 2 ≤ h) :
    let P := p ^ ((h+1)/2)
    let B := p ^ (h/2)
    let c := p ^ ((h-1)/2) + 1
    1 < P ∧ P < p^h ∧ B * P = p^h ∧ B ≤ P ∧
      (p-1) + (P+1) = p*c ∧ B + 1 ≤ p*c := by
  intro P B c
  have hpP : 1 < P := Nat.one_lt_pow (by omega : (h+1)/2 ≠ 0) hp
  have hb : B ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have he : (p-1) + (P+1) = p*c := by
    have e : P = p * p^((h-1)/2) := by
      rw [← pow_succ',show (h-1)/2 + 1 = (h+1)/2 by omega]
    dsimp only [c]
    rw [Nat.mul_add,← e,Nat.mul_one]
    omega
  refine ⟨hpP,Nat.pow_lt_pow_right hp (by omega),?_,hb,he,by omega⟩
  rw [← pow_add,show h/2 + (h+1)/2 = h by omega]

#print axioms Andreev.Trace.Sharp.moved
#print axioms Andreev.Trace.Sharp.powers

end Andreev.Trace.Sharp
