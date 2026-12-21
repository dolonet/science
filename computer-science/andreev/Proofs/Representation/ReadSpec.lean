import WordArray
import OneCopyRead

namespace Andreev.Bit

open Andreev.Projection Andreev.Network

/-- An index for a family of decoding problems. The data supplied
to a machine will be explicit words extracted from this structure. -/
structure ReadSpec where
  K : Type
  [field : Field K]
  [dec : DecidableEq K]
  q : ℕ
  k : ℕ
  n : ℕ
  accepts : (Fin n → Bool) → Prop
  e : Fin q ≃ K
  w : ReadableTable K k accepts
  lt : k < q

attribute [instance] ReadSpec.field ReadSpec.dec

def ReadSpec.Fits (s : ReadSpec) :=
  {f : BoundedPolynomial s.K s.k // ∀ x, s.w.matrix x (f.val.eval x) = true}

def ReadSpec.queries (s : ReadSpec) : List Request :=
  (script s.e s.w (List.finRange s.n).reverse).map request

def ReadSpec.answers (s : ReadSpec) (f : s.Fits) : List Bool :=
  (List.finRange s.n).map (s.w.equiv f).val

def ReadSpec.coefficients (s : ReadSpec) (f : s.Fits) : List Bool :=
  bitTape s.e f.val

#print axioms ReadSpec.queries
#print axioms ReadSpec.answers
#print axioms ReadSpec.coefficients

end Andreev.Bit
