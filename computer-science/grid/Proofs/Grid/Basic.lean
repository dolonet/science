import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! A window and all its images are finite supports in the same ambient group. -/
namespace Grid
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def shift (U : Finset G) (v : G) : Finset G := U.image (· + v)

def Matches (A B : Finset G) (v : G) (E : Finset G) : Prop :=
  shift A v ⊆ E ∧ Disjoint (shift B v) E

def Search (A B T E : Finset G) : Prop := ∃ v ∈ T, Matches A B v E

structure Valid (X A B T : Finset G) : Prop where
  sep : Disjoint A B
  mask : (A ∪ B).Nonempty
  active : T.Nonempty
  fits : ∀ v ∈ T, shift (A ∪ B) v ⊆ X

end Grid

