import TourReadLength
import OffsetReach
import NeighborSum

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls Andreev.Two.Affine

theorem city_readings {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra Bit F] [CharP F 2] {m d r : ℕ} (e : BitFrame F m)
    (K : Type) [Field K] [Fintype K] [Algebra F K]
    (card : Fintype.card K = Fintype.card F ^ 2)
    (size : d^2+1 ≤ 2^r) (marker : d+r+1+3 < m)
    (room : 4 * readLength d ≤ Fintype.card F) :
    ∃ (T : Finset K) (Y : Type), Finite Y ∧ T.card = 2 * readLength d ∧
      ∀ read : Place d → List (Place d), (∀ u v, v ∈ read u → Adjacent u v) →
      ∃ (S : RowSystem F K (Place d) Y Empty (Place d) T)
        (M : (Place d → F) →ₗ[F] (Place d → F)),
        S.TransferProperty (readLength d) M ∧
        ∀ f u, M f u = ((read u).map f).sum := by
  obtain ⟨s⟩ := tags_exist size
  let x := placeMap e s (by omega)
  let refl := fun j => slide (localOffset e d r j)
  let off := fun c => e.alpha⁻¹ * spillOffset e d r c
  obtain ⟨T,Y,fy,ht,all⟩ := affine_readings K card x (Function.Embedding.refl _)
    e.alpha⁻¹ (inv_ne_zero (e.alpha_ne_zero (by omega))) (place_separate e s marker)
    refl off (Equiv.emptySum Empty (Place d))
    (by rw [Fintype.card_fin,spill_card]; exact read_length d) room
  refine ⟨T,Y,fy,ht,?_⟩
  intro read adj
  obtain ⟨w,b,eq⟩ := neighbor_sum x e.alpha⁻¹ refl off read
    (fun u v h => offset_reach e s marker (adj u v h))
  obtain ⟨S,_,hs⟩ := all w b
  exact ⟨S,_,hs,eq⟩

#print axioms city_readings

end Andreev.Direct
