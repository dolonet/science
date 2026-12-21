import ReadDigit
import WordSearch
import WordSum

namespace Andreev.Bit

universe u

/-- Uniform access to coefficients, also after replacing the input by
any word from which the original input can be computed. -/
def PolyCost {I : Type u} {A : Type} (x : I → List A) {p : I → ℕ}
    (f : ∀ t, Polynomial (ZMod (p t))) : Prop :=
  ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (r : J → I) (j : J → ℕ),
    WordTime y (fun s => x (r s)) → WordTime y (fun s => marks (j s)) →
    WordTime y (fun s => marks ((f (r s)).coeff (j s)).val)

#print axioms PolyCost

end Andreev.Bit
