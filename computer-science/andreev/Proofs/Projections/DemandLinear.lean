import Demand

namespace Andreev.VNP

open MvPolynomial
open scoped BigOperators

variable {U R : Type} [Field R] {n D : ℕ}

theorem demand_linear (x : Fin n → MvPolynomial U R) (e : Fin n → ℕ)
    (i j : Fin n) (a b : R) (m : Fin (D+1)) (d : ℕ) :
    low d ((C a * x i + C b * x j) ^ m.val * demand x e) =
      ∑ r : Fin (D+1), C (splitWeight a b m.val r.val) *
        low d (demand x (raisePair e i j r.val (m.val-r.val))) := by
  let term (r : ℕ) := C (splitWeight a b m.val r) *
    low d (demand x (raisePair e i j r (m.val - r)))
  change _ = ∑ r : Fin (D+1), term r.val
  rw [Fin.sum_univ_eq_sum_range term, add_pow, Finset.sum_mul, low_sum]
  calc
    _ = ∑ r ∈ Finset.range (m.val + 1), term r := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp [term]
      rw [← low_C_mul, demand_raise]
      congr 1
      simp only [splitWeight, mul_pow, C_mul, C_pow, map_natCast]
      ac_rfl
    _ = _ := by
      apply Finset.sum_subset (Finset.range_subset.mpr m.isLt)
      intro r _ hr
      have h : m.val < r := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hr
      simp [term, splitWeight, Nat.choose_eq_zero_of_lt h]

#print axioms Andreev.VNP.demand_linear

end Andreev.VNP
