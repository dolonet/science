import WideForward
import AllowedLinear
import SelectTests
import RetainLinear

namespace Andreev.Bit

open Polynomial Andreev.Trace

universe v

structure WideTable {u : ℕ} {F T K : Type} [Field F] [Field K] (y : T → K)
    (U : Submodule F (T → Fin u → F)) (k : ℕ) where
  marked : K → Set K
  read : T → K → (Fin u → F)
  encode : ↥U ≃ {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ marked z}
  reads : ∀ a t, read t ((encode a).val.eval (y t)) = a.val t

variable {I : Type v} {A : Type} {K T F : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (F i)]
  {u : I → ℕ} {y : ∀ i, T i → K i} {U : ∀ i, Submodule (F i) (T i → Fin (u i) → F i)} {k : I → ℕ}

structure WideTableTime (x : I → List A) (z : ∀ i, Numbering (K i))
    (t : ∀ i, Numbering (T i)) (f : ∀ i, Numbering (F i))
    (r : ∀ i, WideTable (y i) (U i) (k i)) : Prop where
  cells : TestTime x (fun i => (z i).prod (z i)) (fun i a => a.2 ∈ (r i).marked a.1)
  read : MatrixTime x (fun i => (t i).prod (z i)) (fun i => Numbering.fin (u i)) f
    (fun i p j => (r i).read p.1 p.2 j)
  forward : ∀ (J : Type v) {G : Type} [Fintype G] {w : J → List G}
    (s : J → I) (a : ∀ j, ↥(U (s j))),
    WordTime w (fun j => x (s j)) →
    MatrixTime w (fun j => t (s j)) (fun j => Numbering.fin (u (s j))) (fun j => f (s j))
      (fun j a' k => (a j).val a' k) →
    MapTime w (fun j => z (s j)) (fun j => z (s j))
      (fun j v => (((r (s j)).encode (a j)).val.eval v))

#print axioms WideTable
#print axioms WideTableTime

end Andreev.Bit
