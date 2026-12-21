import PositiveSupport

namespace Andreev.Cuts

open MvPolynomial

variable {F X K : Type} [Field F]

/-- A projected cell is a scalar or one variable. -/
abbrev Factor (F X : Type) := F ⊕ X

def scalar : Factor F X → F := Sum.elim id (fun _ => 1)

noncomputable def power : Factor F X → (X →₀ ℕ) :=
  Sum.elim (fun _ => 0) (fun x => Finsupp.single x 1)

noncomputable def asPoly : Factor F X → MvPolynomial X F := Sum.elim C MvPolynomial.X

noncomputable def amount (S : Finset K) (f : K → Factor F X) : X →₀ ℕ :=
  ∑ i ∈ S, power (f i)

def volume [Fintype X] (a : X →₀ ℕ) : ℕ := ∑ x, a x

noncomputable def imageNW [Field K] [Fintype K] (k : ℕ) (u : K × K → Factor F X) :=
  MvPolynomial.eval₂Hom C (fun c => asPoly (u c)) (Andreev.Projection.nisanWigderson K F k)

theorem factor_eq (a : Factor F X) :
    asPoly a = monomial (power a) (scalar a) := by
  cases a <;> rfl

#print axioms factor_eq
#print axioms imageNW

end Andreev.Cuts
