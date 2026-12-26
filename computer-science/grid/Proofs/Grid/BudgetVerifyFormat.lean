import Grid.BudgetVerifyEvidence

/-! Exact syntax and dimension bounds of accepted serialized instances.
All dimension checks happen before the indexed verifier is run. -/
namespace Grid.BudgetVerify
open Finset MatchCost
open Pipeline (little little_budget)

theorem readWord_reencode {bits digits rest : List Bool}
    (h : readWord bits = some (digits,rest)) : bits = word (little digits) ++ rest := by
  rw [word,← readWord_canonical h]
  exact readWord_exact h

theorem sides_exact {d : ℕ} {bits : List Bool} {s : List ℕ} {rest : List Bool}
    (h : readSides d bits = some (s,rest)) : bits = fields s ++ rest := by
  induction d generalizing bits s rest with
  | zero =>
    simp [readSides] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ d ih =>
    unfold readSides at h
    obtain ⟨⟨digits,tail⟩,hd,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨as,rs⟩,ha,h⟩ := Option.bind_eq_some.mp h
    change some (little digits::as,rs) = some (s,rest) at h
    injection h with h
    cases h
    change bits = (word (little digits) ++ fields as) ++ rest
    rw [readWord_reencode hd,ih ha,List.append_assoc]

theorem checkBox_fields {s : List ℕ} {b t : List Bool} {x : Box}
    (h : checkBox s b t = some x) : x.sides = s ∧ x.budget = b ∧ x.rows = t := by
  simp only [checkBox] at h
  split at h
  · split at h
    · injection h with h
      subst x
      exact ⟨rfl,rfl,rfl⟩
    · contradiction
  · contradiction

theorem readRect_exact {bits : List Bool} {x : Box} (h : readRect bits = some x) :
    bits = printRect x.sides (little x.budget) x.rows ∧
    x.budget = budgetWord (little x.budget) := by
  unfold readRect at h
  obtain ⟨⟨ds,a⟩,hd,h⟩ := Option.bind_eq_some.mp h
  change (if little ds ≤ a.length then
      (readSides (little ds) a).bind (fun p =>
        (readWord p.2).bind (fun v => checkBox p.1 v.1 v.2))
      else none) = some x at h
  by_cases hdlen : little ds ≤ a.length
  · rw [if_pos hdlen] at h
    obtain ⟨⟨s,b⟩,hs,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨k,t⟩,hk,h⟩ := Option.bind_eq_some.mp h
    dsimp only at hk h
    obtain ⟨h₁,h₂,h₃⟩ := checkBox_fields h
    rw [h₁,h₂,h₃,printRect,(sides_length hs).1,
      readWord_reencode hd,sides_exact hs,readWord_reencode hk]
    exact ⟨rfl,readWord_canonical hk⟩
  · rw [if_neg hdlen] at h
    contradiction

theorem readRow_exact {bits : List Bool} {x : Box} (h : readRow bits = some x) :
    x.sides = [x.rows.length.size-1] ∧
    bits = printInstance (x.rows,little x.budget) ∧
    x.budget = budgetWord (little x.budget) := by
  unfold readRow at h
  obtain ⟨⟨k,t⟩,hk,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨h₁,h₂,h₃⟩ := checkBox_fields h
  rw [h₁,h₂,h₃,← binaryWidth_eq]
  exact ⟨rfl,readWord_reencode hk,readWord_canonical hk⟩

private theorem fields_len (s : List ℕ) : 2*s.length ≤ (fields s).length := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    change 2*(s.length+1) ≤ (word a ++ fields s).length
    rw [List.length_append,word,field_length]
    omega

theorem readRect_dimensions {bits : List Bool} {x : Box} (h : readRect bits = some x) :
    x.sides.length ≤ bits.length ∧ x.budget.length ≤ bits.length ∧ x.rows.length ≤ bits.length := by
  obtain ⟨hb,hk⟩ := readRect_exact h
  rw [hb]
  unfold printRect
  simp only [List.length_append,word,field_length]
  have hd := fields_len x.sides
  have ht := congrArg List.length hk
  omega

theorem readRow_dimensions {bits : List Bool} {x : Box} (h : readRow bits = some x) :
    x.sides.length ≤ bits.length ∧ x.budget.length ≤ bits.length ∧ x.rows.length ≤ bits.length := by
  obtain ⟨hd,hb,hk⟩ := readRow_exact h
  rw [hb,printInstance_length,hd]
  have ht := congrArg List.length hk
  simp only [budgetWord,List.length_map,List.length_finRange] at ht
  simp only [List.length_cons,List.length_nil]
  omega

theorem cell_input_bound (x : Box) : volume x.h ≤ x.rows.length := by
  rw [x.full_rows]
  exact (Nat.le_succ _).trans (Estimates.twoPow _)

theorem evidence_input_bound (x : Box) (M : ℕ) (h : x.rows.length ≤ M) :
    x.rows.length * stride (volume x.h) ≤ M*(2*M+M*M) := by
  have hn := (cell_input_bound x).trans h
  exact Nat.mul_le_mul h (Nat.add_le_add (Nat.mul_le_mul_left 2 hn) (Nat.mul_le_mul hn hn))

end Grid.BudgetVerify
