import PowerDescent

open Polynomial
open scoped BigOperators

namespace Andreev.Two

/-- Each fixed value of the quadratic Frobenius has exactly as many trace
preimages as the base field has elements. -/
theorem sum_fiber {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [DecidableEq K] [Algebra F K] (card : Fintype.card K = Fintype.card F ^ 2)
    (σ : K →+* K) (frob : ∀ t, σ t = t ^ Fintype.card F)
    (δ : K) (fix : σ δ = δ) :
    (Finset.univ.filter (fun t : K => t + σ t = δ)).card = Fintype.card F := by
  let P := Fintype.card F
  have hP : 1 < P := Fintype.one_lt_card
  have involution (t : K) : σ (σ t) = t := by
    rw [frob (σ t), frob t, ← pow_mul, ← pow_two, ← card]
    exact FiniteField.pow_card t
  let fixed := Finset.univ.filter (fun y : K => σ y = y)
  let fiber (y : K) := Finset.univ.filter (fun t : K => t + σ t = y)
  have fixed_bound : fixed.card ≤ P := by
    let p : K[X] := X ^ P - X
    have degree : p.natDegree = P := FiniteField.X_pow_card_sub_X_natDegree_eq K hP
    rw [← degree]
    apply Polynomial.card_le_degree_of_subset_roots
    intro y hy
    have hy' : σ y = y := (Finset.mem_filter.mp (Finset.mem_val.mp hy)).2
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hP),
      Polynomial.IsRoot.def]
    simpa [p, ← frob y] using sub_eq_zero.mpr hy'
  have fiber_bound (y : K) : (fiber y).card ≤ P := by
    let p : K[X] := X ^ P + X - C y
    have degree : p.natDegree = P := by
      change ((X ^ P + X : K[X]) - C y).natDegree = P
      rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simpa only [natDegree_X, natDegree_X_pow] using hP
    have nonzero : p ≠ 0 := by
      apply ne_zero_of_natDegree_gt
      rw [degree]
      exact Nat.zero_lt_of_lt hP
    rw [← degree]
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    have ht' : t + σ t = y := (Finset.mem_filter.mp (Finset.mem_val.mp ht)).2
    rw [Polynomial.mem_roots nonzero, Polynomial.IsRoot.def]
    simp only [p, eval_sub, eval_add, eval_pow, eval_X, eval_C, ← frob t]
    rw [add_comm, ht', sub_self]
  have count : Fintype.card K = ∑ y ∈ fixed, (fiber y).card := by
    change (Finset.univ : Finset K).card = _
    apply Finset.card_eq_sum_card_fiberwise
    intro t _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, involution, add_comm]
  change (fiber δ).card = P
  apply le_antisymm (fiber_bound δ)
  apply le_of_not_gt
  intro small
  have strict : (∑ y ∈ fixed, (fiber y).card) < ∑ _y ∈ fixed, P := by
    apply Finset.sum_lt_sum (fun y _ => fiber_bound y)
    exact ⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fix⟩, small⟩
  have upper : (∑ _y ∈ fixed, P) ≤ P ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, pow_two]
    exact Nat.mul_le_mul_right P fixed_bound
  exact (not_lt_of_ge card.ge) (count ▸ strict.trans_le upper)

#print axioms sum_fiber

end Andreev.Two
