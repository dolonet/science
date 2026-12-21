import TourArrays
import EdgeLabel

namespace Andreev.Direct

open Andreev.Cuts DG285.HCProjection

variable {F : Type} [Field F] {d M : ℕ}

theorem tour_labels (e : Fin (M+1) ↪ F) (root : Fin M) (hd : 0 < d) (p : Route d M)
    (t : Tours root) {B : Type} [CommMonoid B] (g : Option (Arc (Fin M)) → B) (unit : g none = 1) :
    let f := tourArray e hd p t
    (∏ u, g (edgeLabel e root p u (f u) (((tourRead hd p u).map f).sum))) =
      ∏ j, g (some (j,t.val j)) := by
  let f := tourArray e hd p t
  let w := fun u => g (edgeLabel e root p u (f u) (((tourRead hd p u).map f).sum))
  let a : Fin M ↪ Place d :=
    ⟨firstSite p,fun _ _ h => p.path.injective (congrArg (fun u : Place d => u.2.1) h)⟩
  have off (u : Place d) (_ : u ∈ Finset.univ) (hu : u ∉ Finset.univ.map a) : w u = 1 := by
    have ne (j : Fin M) : firstSite p j ≠ u :=
      fun h => hu (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,h⟩)
    exact (congrArg g (edge_none e root p u ne _ _)).trans unit
  change (∏ u, w u) = _
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map a)) off,Finset.prod_map]
  refine Eq.trans ?_ (visit_product t (fun i j => g (some (i,j))))
  apply Finset.prod_congr rfl
  intro i _
  have read : tourRead hd p (firstSite p i) = firstRead p (firstSite p i) := if_pos rfl
  change g (edgeLabel e root p (firstSite p i) (f (firstSite p i))
    (((tourRead hd p (firstSite p i)).map f).sum)) = _
  rw [read,edge_label e root p t f rfl i]

#print axioms tour_labels

end Andreev.Direct
