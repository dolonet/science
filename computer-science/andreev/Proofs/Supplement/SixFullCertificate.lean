import SixFullData

namespace Andreev.SixCheck

open scoped BigOperators

/-- Apply the transposed binary matrix to its vector of coefficient bits. -/
def packedColumnSum (w M v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => packedColumnSum w M v n ^^^
      (if v.testBit n then packedRow w M n else 0)

private theorem full_wt_xor (a b k : ℕ) :
    wt (a ^^^ b) k = wt a k + wt b k := by
  unfold wt
  rw [Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem packedColumnSum_bit (w M v n i : ℕ) :
    wt (packedColumnSum w M v n) i =
      ∑ j : Fin n, wt v j.val * wt (packedRow w M j.val) i := by
  induction n with
  | zero => simp [packedColumnSum, wt]
  | succ n ih =>
    rw [packedColumnSum, full_wt_xor, ih, Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    congr 1
    cases h : v.testBit n <;> simp [wt, h]

theorem packedColumnSum_eval {n t M v i : ℕ} :
    wt (packedColumnSum (n+t) M v n) i =
      E (n := n) (t := t) M (fun j => wt v j.val) i :=
  packedColumnSum_bit (n+t) M v n i

/- Each witness satisfies the 1800 equations used in the existing certificate.
The seven higher coordinates are queries and impose no constraints. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fullWitness_matrix (j : Fin 6) :
    packedColumnSum 1807 sixStart (fullWitness j) 1800 % (2^1800) =
      2^(620 + j.val) := by
  fin_cases j <;> rfl

theorem fullWitness_equations (j : Fin 6) (i : Fin 1800) :
    E (t := 7) sixStart (fun t : Fin 1800 => wt (fullWitness j) t.val) i.val =
      wt (2^(620 + j.val)) i.val := by
  rw [← packedColumnSum_eval (n := 1800)]
  have h := congrArg (fun w : ℕ => w.testBit i.val) (fullWitness_matrix j)
  simp only [Nat.testBit_mod_two_pow, i.isLt, decide_True, Bool.true_and] at h
  simp only [wt, h]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.packedColumnSum_bit
#print axioms Andreev.SixCheck.packedColumnSum_eval

#print axioms Andreev.SixCheck.fullWitness_matrix
#print axioms Andreev.SixCheck.fullWitness_equations
