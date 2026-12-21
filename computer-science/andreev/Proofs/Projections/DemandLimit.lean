import Demand

namespace Andreev.VNP

open MvPolynomial
open scoped Classical

variable {U R : Type} [Field R] {n D : ℕ}

theorem demand_limit {x : Fin n → MvPolynomial U R} (p : Positive U R x)
    (e : Fin n → ℕ) {d : ℕ} (hd : d ≤ D) :
    low d (demand x e) = ∑ z : Fin n → Fin (D+1),
      if (∀ i, (z i).val = e i) then low d (demand x (fun i => (z i).val)) else 0 := by
  by_cases bounded : ∀ i, e i ≤ D
  · let z : Fin n → Fin (D+1) := fun i => ⟨e i, Nat.lt_succ_of_le (bounded i)⟩
    rw [Finset.sum_eq_single z]
    · rw [if_pos (fun _ => rfl)]
    · intro w _ hw
      apply if_neg
      intro h
      exact hw (funext fun i => Fin.ext (h i))
    · exact fun hz => (hz (Finset.mem_univ z)).elim
  · obtain ⟨i, hi⟩ : ∃ i, D < e i := by
      simpa only [not_forall, not_le] using bounded
    have split : demand x e =
        x i ^ e i * ∏ j in Finset.univ.erase i, x j ^ e j :=
      (Finset.mul_prod_erase Finset.univ (fun j => x j ^ e j) (Finset.mem_univ i)).symm
    rw [split, low_overflow _ _ (p.free i) (lt_of_le_of_lt hd hi)]
    symm
    apply Finset.sum_eq_zero
    intro w _
    apply if_neg
    intro h
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ (w i).isLt)) (h i ▸ hi)

#print axioms Andreev.VNP.demand_limit

end Andreev.VNP
