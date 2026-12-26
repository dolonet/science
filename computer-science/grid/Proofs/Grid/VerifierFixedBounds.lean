import Grid.VerifierFixed

/-! A polynomial gate bound for one formula on all fixed-length strings. -/
namespace Grid.Verifier.Fixed
open Finset Gate

/-- m is the number of input bits in the truth table and budget combined. -/
def witnessBound (m : ℕ) := m+1 + (2*m^2+m^3)
def branchBound (m : ℕ) := 4 + 4*witnessBound m + polynomial m
def fixedBound (m : ℕ) := 1 + (m+1)*(branchBound m+1)

theorem data_length (n : ℕ) :
    Fintype.card (Count n ⊕ Data n) = 2^n+1 + capacity n := by
  simp [Count,Data,Fintype.card_sum]

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G} {k : ℕ}

theorem data_bound (X : Finset G) (k : ℕ) :
    Fintype.card (Count X.card ⊕ Data X.card) ≤ witnessBound (2^X.card + k) := by
  rw [data_length]
  exact Nat.add_le_add (by omega) (witness_size X k)

theorem branch_bound (X : Finset G) (full : Bool) (k : ℕ) (r : Count X.card) :
    (branch X full k r).2.cost ≤ branchBound (2^X.card+k) := by
  have hw := data_bound X k
  rw [data_length] at hw
  have hv := verifier_size X full (used r) k
  rw [cost_eq] at hv
  rw [branch,cost_eq]
  simp only [Count,Data,Fintype.card_fin,foldSize]
  unfold branchBound
  omega

theorem fixed_size (X : Finset G) (full : Bool) (k : ℕ) :
    (check X full k).2.cost ≤ fixedBound (2^X.card+k) := by
  apply (any_bound _ (branch_bound X full k) Finset.univ.toList).trans
  simp only [length_toList,card_univ,Count,Fintype.card_fin,fixedBound]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1

/-- The gate family is independent of every truth-table, budget and
witness bit. The disjunction over all arities is inside the formula. -/
theorem fixed_verifier (o : Anchor G) (hx : X.Nonempty) (full : Bool) (k : ℕ) :
    let m := 2^X.card + k
    Fintype.card (Count X.card ⊕ Data X.card) ≤ witnessBound m ∧
    (check X full k).2.cost ≤ fixedBound m ∧
    ∀ (b : Fin k → Bool) (f : Address X → Bool),
      Certificate.Dictionary X full
        ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
        (Complexity.Projection.value b) ↔
      ∃ t w, eval (fill b t w f) (check X full k).2 = true :=
  ⟨data_bound X k,fixed_size X full k,correct o hx full⟩

end Grid.Verifier.Fixed
