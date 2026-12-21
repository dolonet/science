import TimedLists
import ExactPadding
import RetainTime
import OrientedTime
import CopyTests
import PlacementPull

namespace Andreev.Bit

open Andreev.Network Polynomial

universe u

/-- All fitting polynomials are in the range of the same coloring map. -/
structure GraphTable {V E D : Type} (H : Graph V E D) (K : Type) [Field K] (k : ℕ) where
  address : D ↪ K
  marked : K → Set K
  read : D → K → Bool
  encode : {f // H.Passes f} ≃ {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ marked z}
  reads : ∀ f i, read i ((encode f).val.eval (address i)) = H.hit f.val (H.data i)

variable {I : Type u} {A : Type} {V E D K : I → Type} [∀ i, Field (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}

structure GraphTableTime (x : I → List A) (v : ∀ i, Numbering (V i))
    (d : ∀ i, Numbering (D i)) (z : ∀ i, Numbering (K i))
    (r : ∀ i, GraphTable (H i) (K i) (k i)) : Prop where
  address : MapTime x d z (fun i j => (r i).address j)
  cells : TestTime x (fun i => (z i).prod (z i)) (fun i a => a.2 ∈ (r i).marked a.1)
  bits : TestTime x (fun i => (d i).prod (z i)) (fun i a => (r i).read a.1 a.2 = true)
  forward : ∀ (J : Type u) {G : Type} [Fintype G] {w : J → List G}
    (s : J → I) (f : ∀ j, {c // (H (s j)).Passes c}),
    WordTime w (fun j => x (s j)) →
    MapTime w (fun j => v (s j)) (fun _ => colorNum) (fun j => (f j).val) →
    MapTime w (fun j => z (s j)) (fun j => z (s j))
      (fun j a => (((r (s j)).encode (f j)).val.eval a))

#print axioms GraphTable
#print axioms GraphTableTime

end Andreev.Bit
