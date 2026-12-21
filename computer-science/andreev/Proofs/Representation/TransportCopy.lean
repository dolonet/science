import CopyMap
import Colorings
import KeptTime
import ImageNum
import OrbitSide
import Retained

namespace Andreev.Network

/-- Transport a copy map along equalities of its endpoint functions. -/
theorem CopyMap.changeEnds {V E D T B : Type} {H : Graph V E D}
    {u v u' v' : T → B} (C : CopyMap H u v) (hu : u' = u) (hv : v' = v) :
    ∃ C' : CopyMap H u' v', C'.place = C.place ∧ C'.owner = C.owner := by
  subst u'
  subst v'
  exact ⟨C, rfl, rfl⟩

end Andreev.Network

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

/-- Use the comparison endpoints for the retained copy map. -/
theorem Retained.rewire {V E D K : Type} [Fintype E] [Field K] [DecidableEq K]
    {H : Graph V E D} {c : K} {B : ℕ} (p : Retained H c B)
    {l : ↥p.F → ↥(p.F.image (orb 1))} {r : ↥p.F → ↥(p.F.image (orb c))}
    (hl : l = fun i => ⟨orb 1 i.val, Finset.mem_image_of_mem _ i.property⟩)
    (hr : r = fun i => ⟨orb c i.val, Finset.mem_image_of_mem _ i.property⟩) :
    ∃ C : CopyMap H (Andreev.Comparison.tail l _) (Andreev.Comparison.head _ r),
      C.place = p.copy.place ∧ C.owner = p.copy.owner := by
  apply p.copy.changeEnds
  · rw [hl]
    rfl
  · rw [hr]
    rfl

end Andreev.Bit

#print axioms Andreev.Network.CopyMap.changeEnds
#print axioms Andreev.Bit.Retained.rewire
