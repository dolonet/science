import DirectLower
import SimpleProjection

namespace Andreev.Direct

open DG285.Plane Andreev.Projection DG29.NW

/-- The order is realized by a finite indexing field. The cycle on index n has n+2 vertices. -/
def CycleOrderAt (B : Type) [Field B] (n q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q ∧
    IsProjection (nisanWigderson K B (johnson (Fintype.card K))) (HC B n)

def CycleMinimum (B : Type) [Field B] (Q : ℕ → ℕ) : Prop :=
  ∀ n, CycleOrderAt B n (Q n) ∧ ∀ q, CycleOrderAt B n q → Q n ≤ q

theorem cycle_minimum (B : Type) [Field B] (exists_order : ∀ n, ∃ q, CycleOrderAt B n q) :
    ∃! Q, CycleMinimum B Q := by
  classical
  let Q := fun n => Nat.find (exists_order n)
  have least : CycleMinimum B Q :=
    fun n => ⟨Nat.find_spec (exists_order n),fun _ h => Nat.find_min' (exists_order n) h⟩
  exact ⟨Q,least,fun C h => funext fun n =>
    le_antisymm ((h n).2 _ (least n).1) ((least n).2 _ (h n).1)⟩

theorem minimum_lower {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 → ∀ (B : Type) [Field B] (Q : ℕ → ℕ),
      CycleMinimum B Q →
      (2-ε)*((n+2 : ℕ) : ℝ)^2*Real.logb 2 (n+2 : ℕ) ≤ (Q n : ℝ) := by
  obtain ⟨N,limit⟩ := direct_lower he
  refine ⟨N,fun n hn B _ Q h => ?_⟩
  obtain ⟨K,_,_,card,proj⟩ := (h n).1
  rw [← card]
  exact limit n hn K B proj

#print axioms cycle_minimum
#print axioms minimum_lower

end Andreev.Direct
