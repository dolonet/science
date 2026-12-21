import SiteFactors

namespace Andreev.Subfield

open Finset Polynomial
open scoped BigOperators

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]
variable {x : V → K} {d : V × V → K} {P : ℕ}

theorem slice_divides (hx : Function.Injective x) (h : cleared x d P = 0) (j : V) :
    (X - C (x j)) ^ P ∣ slice x d j := by
  have rest : (X - C (x j)) ^ P ∣
      ∑ k in univ.erase j, slice x d k * piece x k ^ P := by
    apply dvd_sum
    intro k hk
    have hjk : j ∈ univ.erase k := mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ j⟩
    have factor : X - C (x j) ∣ piece x k :=
      dvd_prod_of_mem (fun i => X - C (x i)) hjk
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd factor P) _
  have split : (∑ k in univ.erase j, slice x d k * piece x k ^ P) +
      slice x d j * piece x j ^ P = 0 :=
    (sum_erase_add univ (fun k => slice x d k * piece x k ^ P) (mem_univ j)).trans h
  have coprime : IsCoprime (X - C (x j)) (piece x j) := by
    apply IsCoprime.prod_right
    intro k hk
    exact pairwise_coprime_X_sub_C hx (mem_erase.mp hk).1.symm
  apply (coprime.pow (m := P) (n := P)).dvd_of_dvd_mul_right
  rw [eq_neg_of_add_eq_zero_right split]
  exact dvd_neg.mpr rest

#print axioms Andreev.Subfield.slice_divides

end Andreev.Subfield
