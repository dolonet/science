import WatchTests

namespace Andreev.Bit

open Andreev.Network Polynomial

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, DecidableEq (V i)] [∀ i, Field (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)}
  {r : ∀ i, GraphTable (watchGraph (H i)) (K i) (k i)}
theorem GraphTableTime.passToValues
    (h : GraphTableTime x v (fun i => watchNum (v i) (e i)) z r)
    (R : ∀ i, E i → Bool → Prop)
    (a : ∀ i, {f // Passing (H i) (R i) f})
    (data : MapTime x v (fun _ => colorNum) (fun i => (a i).val)) :
    MapTime x z z (fun i t => (((r i).forTests (R i) (a i)).val.eval t)) :=
  h.forward _ id (fun i => GraphTable.allColors (a i)) (WordTime.self x) data

theorem GraphTableTime.valuesToPass
    (h : GraphTableTime x v (fun i => watchNum (v i) (e i)) z r)
    (g : GraphTime x v e d H) (size : SizeTime x z)
    (R : ∀ i, E i → Bool → Prop)
    (P : ∀ i, {P : (K i)[X] // P.natDegree ≤ k i ∧ ∀ a, P.eval a ∈ (r i).menu (R i) a})
    (value : MapTime x z z (fun i a => (P i).val.eval a)) :
    MapTime x v (fun _ => colorNum) (fun i => (((r i).forTests (R i)).symm (P i)).val) :=
  h.watchInverse g size (fun i => (r i).underlying (P i)) value

#print axioms GraphTableTime.passToValues
#print axioms GraphTableTime.valuesToPass

end Andreev.Bit
