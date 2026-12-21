import AllowedLinear
import SelectTests
import RetainLinear

namespace Andreev.Bit

open Polynomial Andreev.Trace

universe u

structure VectorTable {F T K : Type} [Field F] [Field K] (y : T → K)
    (U : Submodule F (T → Fin 2 → F)) (k : ℕ) where
  marked : K → Set K
  read : T → K → (Fin 2 → F)
  encode : ↥U ≃ {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ marked z}
  reads : ∀ a t, read t ((encode a).val.eval (y t)) = a.val t

variable {I : Type u} {A : Type} {K T F : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (F i)]
  {y : ∀ i, T i → K i} {U : ∀ i, Submodule (F i) (T i → Fin 2 → F i)} {k : I → ℕ}

structure VectorTableTime (x : I → List A) (z : ∀ i, Numbering (K i))
    (t : ∀ i, Numbering (T i)) (f : ∀ i, Numbering (F i))
    (r : ∀ i, VectorTable (y i) (U i) (k i)) : Prop where
  cells : TestTime x (fun i => (z i).prod (z i)) (fun i a => a.2 ∈ (r i).marked a.1)
  read : MatrixTime x t z (fun i => (f i).two) (fun i => (r i).read)
  forward : ∀ (J : Type u) {G : Type} [Fintype G] {w : J → List G}
    (s : J → I) (a : ∀ j, ↥(U (s j))),
    WordTime w (fun j => x (s j)) →
    MapTime w (fun j => t (s j)) (fun j => (f (s j)).two) (fun j => (a j).val) →
    MapTime w (fun j => z (s j)) (fun j => z (s j))
      (fun j v => (((r (s j)).encode (a j)).val.eval v))

#print axioms VectorTable
#print axioms VectorTableTime

end Andreev.Bit
