import Grid.WhiteProbability
import Grid.SharpLine

/-! The two windows in Appendix D.1. The computation on each
translation class counts truth tables, including all start sets. -/
namespace Grid.White.Examples
open Finset
open SharpLine (anchor)

def two (n : ℕ) := n = 2
instance : DecidablePred two := fun n => inferInstanceAs (Decidable (n = 2))
def pairs (X : Finset ℤ) := (shapes anchor X).filter (fun T => two T.card)
def row : Finset ℤ := {0,1,2}
def sparse : Finset ℤ := {0,1,3}
def a : Finset ℤ := {0,1}
def b : Finset ℤ := {0,2}
def c : Finset ℤ := {0,3}

theorem groups : pairs row = {a,b} ∧ pairs sparse = {a,b,c} := by decide
theorem counts : fits row a = a ∧ (fits row b).card = 1 ∧
    (fits sparse a).card = 1 ∧ (fits sparse b).card = 1 ∧
    (fits sparse c).card = 1 := by decide

end Grid.White.Examples
