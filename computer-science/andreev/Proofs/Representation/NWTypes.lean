import Andreev.Projection
namespace DG29.NW
open Andreev.Projection
open scoped BigOperators Classical
variable (K : Type) [Field K] (k : ℕ)

abbrev Idx := Fin (k+1) ⊕ (K × Fin (k+2))
abbrev Witness := Idx K k → K

def Valid (w : Witness K k) : Prop :=
  (∀ x : K, w (.inr (x,0)) = 0) ∧
  (∀ (x : K) (i : Fin (k+1)), w (.inr (x,i.succ)) =
    w (.inr (x,i.castSucc)) + w (.inl i) * x ^ (i : ℕ))

variable [Fintype K] (R : Type) [CommSemiring R]

noncomputable def output (w : Witness K k) : MvPolynomial (K × K) R :=
  ∏ x : K, MvPolynomial.X (x,w (.inr (x,Fin.last (k+1))))

/- Target for NWTranscript.lean in this namespace (same variables / order as above).
theorem transcript_identity :
    (∑ w : Witness K k, if Valid K k w then output K k R w else 0) =
      nisanWigderson K R k
-/
end DG29.NW
