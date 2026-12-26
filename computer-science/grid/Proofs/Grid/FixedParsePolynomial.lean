import Grid.FixedParseComplete

/-! A single finite certificate verifier for each encoding and polarity.
The time bound measures the length of the two supplied bit strings. -/
namespace Grid.FixedParse
open FiniteProgram BudgetVerify

def accepts (row full : Bool) (x : Bits) : Prop :=
  if row then (∃ b, readRow x = some b ∧ b.yes full) else Languages.positiveBudget full x

private theorem certificate_iff (row full : Bool) (x : Bits) :
    accepts row full x ↔ ∃ w : Bits, w.length ≤ cap x.length ∧
      FixedCheck.program row full (x,w) = true := by
  cases row
  · simp only [accepts,Bool.false_eq_true,if_false,FixedCheck.rect_eqv]
    exact Languages.positive_exact full x
  · simp only [accepts,if_true,FixedCheck.row_eqv]
    exact runRow_exact full x

theorem finite_verifier (row full : Bool) :
    ∃ p : Code (Bits × Bits) Bool, p.safe ∧ ∃ K d : ℕ,
      (∀ x w : Bits, (p.exec (x,w)).1 = FixedCheck.program row full (x,w) ∧
        (p.exec (x,w)).2 ≤ K*(x.length+w.length+1)^d) ∧
      ∀ x, accepts row full x ↔
        ∃ w : Bits, w.length ≤ cap x.length ∧ (p.exec (x,w)).1 = true := by
  obtain ⟨p,hp,A,d,h⟩ := (verifier_code row full).polynomial
  refine ⟨p,hp,A*2^d,d,?_,?_⟩
  · intro x w
    refine ⟨(h (x,w)).1,(Nat.le_add_left _ _).trans ((h (x,w)).2.trans ?_)⟩
    simp only [pair_width,bits_width]
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · intro x
    simp only [fun w => (h (x,w)).1]
    exact certificate_iff row full x

open Complexity.CookTableau

theorem pipeline_finite {q a : ℕ} (P : ListedMachine q a) (zero one : Fin a)
    (input : Bits) (T : ℕ) {full : Bool} {p : Code (Bits × Bits) Bool}
    (h : ∀ x w : Bits, (p.exec (x,w)).1 = FixedCheck.program true full (x,w)) :
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      ∃ out cert, (Pipeline.scanPipeline P zero one input T).value = some out ∧
        cert.length ≤ cap out.length ∧ (p.exec (out,cert)).1 = true := by
  simpa only [h,FixedCheck.row_eqv] using pipeline_runRow P zero one input T full

end Grid.FixedParse
