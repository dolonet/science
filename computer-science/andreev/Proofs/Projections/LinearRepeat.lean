import LinearZero

namespace Andreev.Modular

open scoped Classical

variable {X J K : Type} [Field K] [Fintype K] [Fintype J] [DecidableEq J]

/-- Choose the next linear form only on the rows missed so far. -/
theorem linear_repeat (S : Finset X) (v : X → J → K) (hn : ∀ x ∈ S, ∃ i, v x i ≠ 0)
    (t : ℕ) : ∃ c : Fin t → J → K, Fintype.card K ^ t *
      (S.filter (fun x => ∀ r, ∑ i, c r i * v x i = 0)).card ≤ S.card := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨c,hc⟩ := ih
    let T := S.filter (fun x => ∀ r, ∑ i, c r i * v x i = 0)
    obtain ⟨a,ha⟩ := linear_zero T v (fun x h => hn x (Finset.mem_filter.mp h).1)
    let b : Fin (t+1) → J → K := Fin.cons a c
    have eq : S.filter (fun x => ∀ r, ∑ i, b r i * v x i = 0) =
        T.filter (fun x => ∑ i, a i * v x i = 0) := by
      ext x
      simp only [T, Finset.mem_filter, Fin.forall_fin_succ, b, Fin.cons_zero, Fin.cons_succ]
      tauto
    refine ⟨b, ?_⟩
    rw [eq,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ ha).trans hc

#print axioms linear_repeat

end Andreev.Modular
