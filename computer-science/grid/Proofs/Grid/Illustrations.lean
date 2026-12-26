import Grid.IsolationExamples
import Mathlib.Data.ZMod.Defs

/-! Local matches, the two extreme layers and the wraparound example. -/
namespace Grid.Examples
open Finset

abbrev Cell := ℤ × ℤ
def board : Finset Cell := ({1,2,3} : Finset ℤ) ×ˢ ({1,2,3,4,5} : Finset ℤ)
def picture : Finset Cell := {(1,1),(1,2),(1,5),(2,2),(2,3),(3,3),(3,4)}
def blackDots : Finset Cell := {(0,0),(1,1)}
def whiteDot : Finset Cell := {(0,2)}
def places : Finset Cell := {(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)}
def hits : Finset Cell := {(1,1),(1,2),(2,2),(2,3)}

set_option maxHeartbeats 1500000 in
theorem figure1 :
    picture ⊆ board ∧ fits board (blackDots ∪ whiteDot) = places ∧
    places.card = 6 ∧ hits.card = 4 ∧
    (∀ v, v ∈ hits ↔ v ∈ places ∧ Matches blackDots whiteDot v picture) ∧
    Search blackDots whiteDot places picture := by
  have he : places.filter (fun v =>
      shift blackDots v ⊆ picture ∧ Disjoint (shift whiteDot v) picture) = hits := by decide
  refine ⟨by decide,by decide,by decide,by decide,fun v => ?_,(1,1),by decide,?_⟩
  · rw [← he,mem_filter]; rfl
  · unfold Matches; decide

def sixAt (k : ℕ) := ((eval six {0,2} {3} {1,2,3}).filter (fun E => E.card = k)).card

set_option maxHeartbeats 1500000 in
theorem histogram :
    [sixAt 0,sixAt 1,sixAt 2,sixAt 3,sixAt 4,sixAt 5,sixAt 6] = [0,0,3,8,8,3,0] ∧
    ({1,2,3} : Finset ℤ).image (shift {0,2}) = {{1,3},{2,4},{3,5}} ∧
    ({1,2,3} : Finset ℤ).image (shift {3}) = {{4},{5},{6}} := by decide

/-- Two distinct placements coincide on a four-cell ring. -/
theorem ring_collision :
    ∃ (A : Finset (Fin 4)) (u v : Fin 4),
      A.card = 2 ∧ u ≠ v ∧ shift A u = shift A v ∧
      ∀ E, Matches A ∅ u E ↔ Matches A ∅ v E := by
  refine ⟨{0,2},0,2,by decide,by decide,by decide,fun E => ?_⟩
  have h : shift ({0,2} : Finset (Fin 4)) 0 = shift {0,2} 2 := by decide
  simp only [Matches,h,show shift (∅ : Finset (Fin 4)) 0 = shift ∅ 2 by decide]

end Grid.Examples
