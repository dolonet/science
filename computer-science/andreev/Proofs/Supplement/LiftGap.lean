import LiftVanishing
import TraceControlsField

namespace Andreev.LiftCost

open DG29.TraceControls Polynomial

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra Bit K]
  {ℓ m k : ℕ}

/-- The external rows first undo the zero padding and then read one trace bit.
Uniqueness after fixing all site symbols already implies the gap. -/
theorem padded_gap (T R Z : Finset K)
    (hq : Fintype.card K = 2^(2*m)) (hm : 0 < m) (hℓ : 0 < ℓ)
    (ht : T.card = 2*ℓ) (hk : k = Z.card + (3*ℓ-1))
    (hr : Disjoint T R) (hz : Disjoint (T ∪ R) Z)
    (f : K[X]) (hf : f.natDegree ≤ 3*ℓ-1)
    (unique : ∀ P : K[X], P.natDegree ≤ k → (∀ z ∈ Z, P.eval z = 0) →
      (∀ z ∈ T, P.eval z = (rootProduct Z * f).eval z) →
      (∀ i : ↥R, symbolCheck hq T i.val (P.eval i.val / (rootProduct Z).eval i.val) =
        symbolCheck hq T i.val (f.eval i.val)) → P = rootProduct Z * f) :
    2*m*ℓ ≤ R.card ∧ (2*m-1)*ℓ + 1 ≤ Fintype.card K - k := by
  have lower : 2*m*ℓ ≤ R.card := by
    refine checks_lower T R hq ht (fun i => (symbolCheck hq T i).toAddMonoidHom) f hf hℓ ?_
    intro g hg ht' he
    apply mul_left_cancel₀ (rootProduct_ne_zero Z)
    apply unique
    · exact natDegree_mul_le.trans (by rw [natDegree_rootProduct, hk]; omega)
    · intro z hz'
      rw [eval_mul, (eval_rootProduct_eq_zero_iff Z z).mpr hz', zero_mul]
    · intro z hz'
      rw [eval_mul, eval_mul, ht' z hz']
    · intro i
      have ne : (rootProduct Z).eval i.val ≠ 0 := by
        rw [Ne, eval_rootProduct_eq_zero_iff]
        exact Finset.disjoint_left.mp hz (Finset.mem_union_right T i.property)
      rw [eval_mul, mul_div_cancel_left₀ _ ne]
      exact he i
  have room := Finset.card_le_univ ((T ∪ R) ∪ Z)
  rw [Finset.card_union_of_disjoint hz, Finset.card_union_of_disjoint hr, ht] at room
  have id : (2*m-1)*ℓ + ℓ = 2*m*ℓ := by
    rw [← Nat.succ_mul, show (2*m-1).succ = 2*m by omega]
  exact ⟨lower, by omega⟩

#print axioms padded_gap

end Andreev.LiftCost
