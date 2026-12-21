import MarkedRows

namespace Andreev.Direct

open DG29.TraceControls

theorem row_product {F K X Y D R V B : Type} [Field F] [Field K] [Algebra F K]
    [Fintype K] [Fintype X] [CommMonoid B] {T : Finset K}
    (S : RowSystem F K X Y D R T) (label : X → F → F → Option V) (Z : Finset K)
    (w : Option V → B) (unit : w none = 1) (v : K → K) (f g : X → F)
    (decode : ∀ i, S.readings i
      (v (plainAddress S i) / (Andreev.rootProduct Z).eval (plainAddress S i)) = (f i,g i)) :
    (∏ a, w (rowMark S label Z a (v a))) = ∏ i, w (label i (f i) (g i)) := by
  let address := plainAddress S
  have off (a : K) (_ : a ∈ Finset.univ) (ha : a ∉ Finset.univ.map address) :
      w (rowMark S label Z a (v a)) = 1 := by
    have ne (i : X) : plainAddress S i ≠ a :=
      fun h => ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, h⟩)
    rw [row_unmarked S label Z a (v a) ne, unit]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map address)) off,
    Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  have marked := row_mark S label Z i (v (plainAddress S i))
  dsimp only at marked
  change w (rowMark S label Z (plainAddress S i) (v (plainAddress S i))) = _
  rw [marked, decode i]

#print axioms Andreev.Direct.row_product

end Andreev.Direct
