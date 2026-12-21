import FactorialOrders
import ProjectionCriterion
import RealThresholds
import SmallOrders

namespace Andreev.Cuts

open Andreev.Network DG285.Plane

/-- Even arbitrary caps at the exceptional orders do not fill the gaps. -/
theorem sparse_window (p : ℕ) (hp : 1 < p) (q k : ℕ → ℕ)
    (outside : ∀ x : ℕ, (∀ j : ℕ, x ≠ p ^ j.factorial) → k x = x - 1) :
    ¬ DegreeWindow q k := by
  rintro ⟨A,θ,ha,pos,_,N,w⟩
  obtain ⟨j,big,gap,next⟩ := factorial_orders p hp A ha (max 2 N)
  obtain ⟨i,lo,hi,room⟩ := w (p ^ j.factorial + 1) (by omega)
  have miss (r : ℕ) : q i ≠ p ^ r.factorial := by
    intro eq
    have le := next r (by omega)
    have bad : p ^ (j+1).factorial ≤ q i := by omega
    exact not_le_of_gt (hi.trans_lt gap) (Nat.cast_le.mpr bad)
  have two : 1 < (q i : ℝ) := by exact_mod_cast (show 1 < q i by omega)
  have h := (le_min_iff.mp room).2
  rw [outside _ miss, Nat.cast_sub (show 1 ≤ q i by omega), Nat.cast_one] at h
  linarith [Real.one_lt_rpow two pos]

noncomputable def sparseCap (p x : ℕ) : ℕ := by
  classical
  exact if ∃ j : ℕ, x = p ^ j.factorial then johnson x else x - 1

theorem sparse_failure (p : ℕ) (hp : 1 < p)
    (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)] {q : ℕ → ℕ}
    (card : ∀ i, Fintype.card (K i) = q i) :
    ¬ RealWindows q (sparseCap p) ∧ ¬ FrequentVerifiers K q (sparseCap p) ∧
      ¬ FrequentCycles K q (sparseCap p) := by
  classical
  have fail := sparse_window p hp q (sparseCap p) (by
    intro x h
    exact if_neg (not_exists.mpr h))
  have hk (i : ℕ) : sparseCap p (q i) < q i := by
    have two : 2 ≤ q i := by rw [← card]; exact Fintype.one_lt_card
    have low := (johnson_range (q i) two).2
    unfold sparseCap
    split <;> omega
  obtain ⟨a,b⟩ := projection_criterion K card hk
  exact ⟨mt (real_thresholds _ _).mp fail,mt a.mpr fail,mt (a.mpr ∘ b.mpr) fail⟩

#print axioms sparse_window
#print axioms sparse_failure

end Andreev.Cuts
