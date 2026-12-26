import Grid.RClassCaps
import Grid.FixedParsePolynomial
import Grid.PortFinal

/-! The two dictionary languages use the exact certificate limit of
the binary table verifier. Membership and one-axis hardness refer to
the positive-dimensional rectangular format. -/
namespace Grid.RClass
open FiniteProgram Languages

def budgetVerifier (full : Bool) : Bits × Bits → Bool :=
  guarded BudgetVerify.cap (FixedCheck.program false full)

theorem budgetVerifier_code (full : Bool) : Realized (budgetVerifier full) :=
  guarded_code budget_limit_code (FixedParse.verifier_code false full)

theorem budgetVerifier_exact (full : Bool) (x w : Bits) :
    budgetVerifier full (x,w) = true ↔ w.length ≤ BudgetVerify.cap x.length ∧
      (positiveVerifier full x w).1 = true := by
  unfold budgetVerifier
  rw [guarded_spec,FixedCheck.rect_eqv]

theorem positive_budget (bridge : WitnessBridge) (full : Bool) :
    InNP (positiveBudget full) := by
  have H := guarded_language bridge budget_limit_code (FixedParse.verifier_code false full) 3 3 budget_limit_le
  apply (np_congr ?_).mp H
  intro x
  simpa only [FixedCheck.rect_eqv] using (positive_exact full x).symm

theorem proposition17 (bridge : WitnessBridge) (full : Bool) :
    InNP (positiveBudget full) ∧ FiniteLower.Port.OneAxisHard (positiveBudget full) :=
  ⟨positive_budget bridge full,(FiniteLower.Port.proposition17 full).2⟩

end Grid.RClass
