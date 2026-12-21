import JumpRestrict

namespace Andreev.Trace.Jump

open Polynomial

/-- Two descriptions of the same lists with consecutive degree bounds. -/
structure TwoCaps {K T Y A : Type} [Field K] (p k : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] (x : T → K) (values : A → T → Y) where
  S : K → Set K
  read : T → K → Y
  low : A ≃ Fit k S
  high : (A × K) ≃ Fit (k+1) S
  readLow : ∀ a t, read t ((low a).val.eval (x t)) = values a t
  readHigh : ∀ a z t, read t ((high (a,z)).val.eval (x t)) = values a t
  zero : ∀ a, (high (a,0)).val = (low a).val
  top : ∀ a z, (high (a,z)).val.coeff (k+1) = -z
  same : ∀ a z (b : ZMod p) t, (high (a,z + algebraMap (ZMod p) K b)).val.eval (x t) =
    (high (a,z)).val.eval (x t)

end Andreev.Trace.Jump
