import TourFiber
import HalfFactorial

namespace Andreev.Cuts

open DG285.HCProjection
open scoped Classical

variable {K V : Type} [Field K] [Fintype K] [Fintype V] [DecidableEq V] {k : ℕ}

theorem tour_records (root : V) (hk : k < Fintype.card K)
    (proj : PositiveImage K k (hamiltonianPolynomial root ℝ))
    (j : ℕ) (hj : 0 < j) (high : j < Fintype.card V) :
    (Fintype.card V - 1).factorial ≤ Fintype.card K ^ (Fintype.card K - k) *
      ((j - 1).factorial * (Fintype.card V - j - 1).factorial) := by
  rw [tour_polynomial] at proj
  obtain ⟨cuts⟩ := word_cuts _ (next_injective root) proj j hj high.le
  calc
    _ = Fintype.card (Tours root) := (tours_card root).symm
    _ = ∑ r : Record K k, Fintype.card {x // cuts.tag x = r} := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv cuts.tag)).symm
    _ ≤ ∑ _r : Record K k, (j - 1).factorial * (Fintype.card V - j - 1).factorial :=
      Finset.sum_le_sum fun r _ => by
        convert tour_fiber cuts hj high r using 1
        exact congrArg (fun inst : Fintype {x // cuts.tag x = r} => @Fintype.card _ inst)
          (Subsingleton.elim _ _)
    _ = _ := by simp [record_count K hk]

theorem cycle_bounds (root : V) (hm : 3 ≤ Fintype.card V) (hk : k < Fintype.card K)
    (proj : PositiveImage K k (hamiltonianPolynomial root ℝ)) :
    Fintype.card V ≤ Fintype.card K ∧
    (Fintype.card V - 1).factorial ≤ Fintype.card K ^ (k+1) ∧
    2 ^ (Fintype.card V / 2) ≤ Fintype.card K ^ (Fintype.card K - k) := by
  have cap := (half_factorial _ hm).trans
    (tour_records root hk proj (Fintype.card V / 2) (by omega) (by omega))
  rw [tour_polynomial] at proj
  obtain ⟨u,_,eq⟩ := proj
  have pos : 0 < Fintype.card (Tours root) := by rw [tours_card]; exact Nat.factorial_pos _
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp pos
  refine ⟨row_limit _ (next_injective root) u eq t,?_,
    Nat.le_of_mul_le_mul_right cap (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))⟩
  rw [← tours_card root]
  exact graph_limit _ (next_injective root) u eq

#print axioms tour_records
#print axioms cycle_bounds

end Andreev.Cuts
