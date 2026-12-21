import TraceControlsRows
import PadPolynomials

namespace Andreev.Direct

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}

def plainRows (S : RowSystem F K X Y D R T) (P : X → F → F → Prop) (a : K) : Set K :=
  {z | (∀ i, S.siteAddress i = a → P i (S.readings i z).1 (S.readings i z).2) ∧
       (∀ i, S.auxAddress i = a → S.auxiliary i z = 0)}

def acceptedRows (P : X → F → F → Prop) (M : (X → F) →ₗ[F] (X → F)) (f : X → F) : Prop :=
  ∀ i, P i (f i) (M f i)

def plainAddress (S : RowSystem F K X Y D R T) : X ↪ K where
  toFun := S.siteAddress
  inj' := fun _ _ h => Sum.inl.inj (S.address.injective (Subtype.ext h))

theorem plain_mem (S : RowSystem F K X Y D R T) (i : X) :
    plainAddress S i ∈ T := (S.address (.inl i)).property

#print axioms plainAddress
#print axioms plain_mem

end Andreev.Direct
