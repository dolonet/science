import Mathlib.Algebra.BigOperators.Fin
import Grid.VerifierGates

/-! Comparing a declared rule count with a little-endian binary budget. -/
namespace Grid.Verifier
open Gate Complexity.Projection

theorem split_value {k : ℕ} (b : Fin (k+1) → Bool) :
    value b = (if b 0 then 1 else 0) + 2 * value (b ∘ Fin.succ) := by
  unfold value
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,Function.comp_apply,Fin.val_succ,pow_succ]
  apply congrArg (Nat.add (if b 0 then 1 else 0))
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_comm]

def eqSize : ℕ → ℕ
  | 0 => 1
  | k+1 => eqSize k + 3 + 1

def leSize : ℕ → ℕ
  | 0 => 1
  | k+1 => leSize k + (eqSize k + 3 + 1) + 1

theorem eq_count (k : ℕ) : eqSize k = 1+4*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eqSize,ih]; omega

theorem le_count (k : ℕ) : leSize k = 1+4*k+2*k^2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [leSize,ih,eq_count]; ring

variable {I : Type}

def budgetEq : (k : ℕ) → (Fin k → I) → ℕ → Gate I (eqSize k)
  | 0, _, r => lit (decide (r = 0))
  | k+1, j, r => both (budgetEq k (j ∘ Fin.succ) (r/2))
      (same (lit (decide (r % 2 = 1))) (bit (j 0)))

def budgetOK : (k : ℕ) → (Fin k → I) → ℕ → Gate I (leSize k)
  | 0, _, r => lit (decide (r = 0))
  | k+1, j, r => both (budgetOK k (j ∘ Fin.succ) (r/2))
      (imp (budgetEq k (j ∘ Fin.succ) (r/2))
        (either (lit (decide (r%2=0))) (bit (j 0))))

theorem eq_spec (x : I → Bool) (k : ℕ) (j : Fin k → I) (r : ℕ) :
    eval x (budgetEq k j r) = true ↔ r = value (x ∘ j) := by
  induction k generalizing r with
  | zero => simp [budgetEq,value]
  | succ k ih =>
    rw [budgetEq,eval_both,ih,eval_same,eval_lit,decide_eq_true_eq,eval_bit,split_value]
    rw [Function.comp_apply]
    cases x (j 0) <;> simp [Function.comp_def] <;> omega

theorem budget_spec (x : I → Bool) (k : ℕ) (j : Fin k → I) (r : ℕ) :
    eval x (budgetOK k j r) = true ↔ r ≤ value (x ∘ j) := by
  induction k generalizing r with
  | zero => simp [budgetOK,value]
  | succ k ih =>
    rw [budgetOK,eval_both,ih,eval_imp,eq_spec,eval_either,eval_lit,decide_eq_true_eq,
      eval_bit,split_value]
    rw [Function.comp_apply]
    cases x (j 0) <;> simp [Function.comp_def] <;> omega

end Grid.Verifier
