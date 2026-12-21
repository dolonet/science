import OrbitReadout
import Andreev.Padding

open Polynomial

namespace Andreev.Comparison

variable {K T : Type*} [Field K]

abbrev Pinned (V : Submodule (ZMod 3) (T → ZMod 3)) (e : T) (b : ZMod 3) :=
  {δ : T → ZMod 3 // δ ∈ V ∧ δ e = b}

/-- True reports different endpoint colors. -/
def outcome (z : ZMod 3) : Bool := decide (z ≠ 0)

/-- At each comparison address the local decoder partitions the allowed row. -/
def Readable (x : T → K) (U : Finset K) (D : ℕ)
    (V : Submodule (ZMod 3) (T → ZMod 3)) (e : T) (b : ZMod 3) : Prop :=
  ∃ (S : K → Set K) (read : T → K → Bool)
    (F : Pinned V e b ≃ {Z : K[X] // Old U S D Z}),
    ∀ δ t, read t ((F δ).val.eval (x t)) = outcome (δ.val t)

def Tested (x : T → K) (k : ℕ) (V : Submodule (ZMod 3) (T → ZMod 3))
    (e : T) (b : ZMod 3) : Prop :=
  ∃ (S : K → Set K) (read : T → K → Bool), ∀ A : T → Bool → Prop,
    ∃ F : {δ : Pinned V e b // ∀ t, A t (outcome (δ.val t))} ≃
      {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z ∧
        ∀ t, x t = z → A t (read t (P.eval z))},
      ∀ δ t, read t ((F δ).val.eval (x t)) = outcome (δ.val.val t)

end Andreev.Comparison
