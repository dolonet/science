import Grid.LanguagePositive

/-! The optimization and decision versions use the same positive
dimension guard and the same output layout. -/
namespace Grid.Languages
open BudgetVerify GreedyRun

def optimize (full : Bool) (x : List Bool) :=
  if positive x then (GreedyRun.run full x).value else none

def optimizerCost (full : Bool) (x : List Bool) :=
  (rectMeter x).2+1+(GreedyRun.run full x).visits

theorem optimize_exact :
    ∃ K d : ℕ, ∀ full x, optimizerCost full x ≤ K*(x.length+1)^d ∧
      (optimize full x = none ↔ ¬∃ b, readRect x = some b ∧ 0 < b.sides.length) ∧
      ∀ b, readRect x = some b → 0 < b.sides.length →
        ∃ out, optimize full x = some out ∧ PrintedApprox b full out := by
  obtain ⟨A,i,h⟩ := rectangular_approximation
  obtain ⟨K,d,hk⟩ := extra A i
  refine ⟨K,d,fun full x => ⟨?_,?_,?_⟩⟩
  · exact (Nat.add_le_add_left (h full x).1 _).trans (hk x)
  · rw [← positive_iff]
    by_cases hp : positive x = true
    · obtain ⟨b,hb,_⟩ := (positive_iff _).mp hp
      obtain ⟨out,he,_⟩ := (h full x).2 b hb
      simp [optimize,hp,he]
    · simp [optimize,hp]
  · intro b hb hd
    rw [optimize,if_pos ((positive_iff x).mpr ⟨b,hb,hd⟩)]
    exact (h full x).2 b hb

end Grid.Languages
