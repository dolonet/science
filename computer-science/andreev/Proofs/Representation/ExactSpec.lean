import CollisionMass
import Mathlib.Data.Real.Basic

namespace Andreev.ExactRoute

variable {X : Type} [DecidableEq X]

def Light (R : X → Finset X) (S : Finset X) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, 0 < (R x ∩ R y).card) ∧
  ∀ x ∈ S, ∑ y ∈ S, ((↑(R x ∩ R y).card : ℝ)⁻¹) ≤ 6

def Balanced (R : X → Finset X) (S : Finset X) (m : X → X → X) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, m x y ∈ R x ∩ R y) ∧
  (∀ x ∈ S, ∀ t, (S.filter fun y => m x y = t).card ≤ 12) ∧
  ∀ y ∈ S, ∀ t, (S.filter fun x => m x y = t).card ≤ 12

end Andreev.ExactRoute
