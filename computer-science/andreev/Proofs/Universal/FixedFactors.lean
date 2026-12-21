import OrbitTrace
import OffNodes

namespace Andreev.Subfield

open Andreev.Two Finset
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq K] {r : ℕ} (q : Extension F K r)

private theorem Extension.node_map {S : Finset K} (h : ∀ z ∈ S, q.σ z ∈ S) :
    S.map q.σ.toEquiv.toEmbedding = S := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    exact h z hz
  · rw [card_map]

private theorem Extension.node_value_map (S : Finset K) (x : K) :
    q.σ (nodalValue S x) = nodalValue (S.map q.σ.toEquiv.toEmbedding) (q.σ x) := by
  unfold nodalValue
  rw [map_prod, prod_map]
  exact prod_congr rfl fun z _ => map_sub q.σ x z

theorem Extension.node_value {S : Finset K} (h : ∀ z ∈ S, q.σ z ∈ S) (x : K) :
    q.σ (nodalValue S x) = nodalValue S (q.σ x) := by
  rw [q.node_value_map, q.node_map h]

theorem Extension.node_slope {S : Finset K} (h : ∀ z ∈ S, q.σ z ∈ S) (x : K) :
    q.σ (nodalSlope S x) = nodalSlope S (q.σ x) := by
  unfold nodalSlope
  rw [q.node_value_map, map_erase, q.node_map h]
  rfl

#print axioms Andreev.Subfield.Extension.node_value
#print axioms Andreev.Subfield.Extension.node_slope

end Andreev.Subfield
