import ReadSteps

namespace Andreev.Bit

open Andreev.Projection (BoundedPolynomial)

variable {K : Type} [Field K] {q : ℕ}

private theorem runs_replicate_add (n s : ℕ) (b : Bool) {ops : List Op}
    {bs : List Bool} (hr : Runs ops (s + n * b.toNat) bs) :
    Runs (List.replicate n (.add b) ++ ops) s bs := by
  induction n generalizing s with
  | zero => simpa using hr
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    apply Runs.add
    apply ih
    simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

private theorem get?_ofFn_val {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (List.ofFn f).get? i.val = some (f i) := by
  simp [List.ofFnNthVal, i.isLt]

private theorem runs_step (e : Fin q ≃ K) (x a acc : K) {ops : List Op}
    {bs : List Bool} (hr : Runs ops (e.symm (a + x * acc)).val bs) :
    Runs (stepOps e x a ++ ops) (e.symm acc).val bs := by
  unfold stepOps digits
  simp only [List.map_append, List.map_replicate, List.append_assoc, List.singleton_append]
  apply runs_replicate_add
  apply runs_replicate_add
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  apply Runs.table _ hr
  let pair := (e.symm a, e.symm acc)
  change (transitions e x).get? (finProdFinEquiv pair).val =
    some (e.symm (a + x * acc)).val
  unfold transitions
  rw [get?_ofFn_val]
  simp [pair]

/-- Run coefficients in descending index order, starting with the final entry
of a Horner trace. The continuation receives the first entry. -/
private theorem runs_coefficients (e : Fin q ≃ K) (x : K) (n : ℕ)
    (c : Fin n → K) (acc : Fin (n + 1) → K)
    (h : ∀ i, acc i.castSucc = c i + x * acc i.succ)
    {ops : List Op} {bs : List Bool} (hr : Runs ops (e.symm (acc 0)).val bs) :
    Runs ((List.finRange n).reverse.bind (fun i => stepOps e x (c i)) ++ ops)
      (e.symm (acc (Fin.last n))).val bs := by
  induction n generalizing ops with
  | zero => simpa using hr
  | succ n ih =>
    rw [List.finRange_succ_eq_map]
    simp only [List.reverse_cons, ← List.map_reverse, List.append_bind, List.map_bind,
      List.cons_bind, List.nil_bind, List.append_nil, List.append_assoc]
    apply ih (fun i => c i.succ) (fun i => acc i.succ)
    · intro i
      exact h i.succ
    · apply runs_step
      simpa only [← h 0] using hr

/-- Reading one row emits the decoded truth bit, resets the counter,
and then executes any continuation that starts from zero. -/
theorem row_runs {k : ℕ} (e : Fin q ≃ K) (x : K) (y : K → Bool)
    (f : BoundedPolynomial K k) {ops : List Op} {bs : List Bool} (hr : Runs ops 0 bs) :
    Runs (rowOps e x y f ++ ops) 0 (y (f.val.eval x) :: bs) := by
  let acc (i : Fin (k + 2)) := DG285.Membership.transcript f (.inr (x, i))
  have hZero : acc (Fin.last (k + 1)) = 0 :=
    (DG285.Membership.transcript_horner f).1 x
  have hStep (i : Fin (k + 1)) : acc i.castSucc = f.val.coeff i.val + x * acc i.succ :=
    (DG285.Membership.transcript_horner f).2 x i
  have hEval : acc 0 = f.val.eval x := DG285.Membership.transcript_eval f x
  unfold rowOps
  rw [List.append_assoc, List.append_assoc]
  apply runs_replicate_add
  simp only [Bool.toNat_true, Nat.mul_one, Nat.zero_add]
  rw [← hZero]
  apply runs_coefficients e x (k + 1) (fun i => f.val.coeff i.val) acc hStep
  change Runs (.table _ :: .emit :: ops) _ _
  apply Runs.table _ (Runs.emit hr)
  rw [get?_ofFn_val]
  simp [hEval]

#print axioms row_runs

end Andreev.Bit
