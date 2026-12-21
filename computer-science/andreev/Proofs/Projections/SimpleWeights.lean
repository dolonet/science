import ExpandImage
import HCChain

namespace Andreev.Direct

open Andreev.Projection MvPolynomial

variable {V K : Type} (R : Type) [Field R]

noncomputable def simpleWeight : Option V → MvPolynomial V R
  | none => 1
  | some v => MvPolynomial.X v

noncomputable def simpleCell (S : K → Set K) (m : K → K → Option V)
    (u : K × K) : MvPolynomial V R := by
  classical
  exact if u.2 ∈ S u.1 then simpleWeight R (m u.1 u.2) else 0

def SimpleProjection {A B : Type} (f : MvPolynomial A R) (g : MvPolynomial B R) : Prop :=
  ∃ σ : A → MvPolynomial B R,
    (∀ i, σ i = 0 ∨ σ i = 1 ∨ ∃ j, σ i = MvPolynomial.X j) ∧
      MvPolynomial.eval₂Hom MvPolynomial.C σ f = g

theorem simple_cell (S : K → Set K) (m : K → K → Option V) (u : K × K) :
    simpleCell R S m u = 0 ∨ simpleCell R S m u = 1 ∨
      ∃ j, simpleCell R S m u = MvPolynomial.X j := by
  classical
  rw [simpleCell]
  split
  · right
    cases m u.1 u.2 with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j,rfl⟩
  · exact Or.inl rfl

#print axioms simple_cell

end Andreev.Direct
