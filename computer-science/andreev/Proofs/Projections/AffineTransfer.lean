import AffineTarget
import FirstRow
import MiddleRow
import UniqueFill
import NeighborControls

namespace Andreev.Two.Affine

open DG29.TraceControls

variable {F K X U J E D R : Type} [Field F] [Fintype F] [Fintype X] [DecidableEq F]
  [Fintype U] [Fintype J] [Fintype E] [DecidableEq X]

def cost (g n r t : ℕ) := lengthBound (g+4+t) (n+2*r)

theorem cost_eq (X U J E : Type) [Fintype X] [Fintype U] [Fintype J] [Fintype E] :
    lengthBound (Fintype.card (Family J E)) (Fintype.card (AllSites X U)) =
      cost (Fintype.card J) (Fintype.card X) (Fintype.card U) (Fintype.card E) := by
  rw [maps_card,cost]
  simp only [AllSites,Fintype.card_sum,two_mul]

/-- At each active site, add a weighted sum of affine neighbors.
The original site set determines membership before adding auxiliary addresses. -/
theorem affine_readings (K : Type) [Field K] [Fintype K] [Algebra F K]
    (card : Fintype.card K = Fintype.card F ^ 2)
    (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ)
    (r : J → Reflection F) (e : E → F) (p : D ⊕ R ≃ X)
    {l : ℕ} (size : l = cost (Fintype.card J) (Fintype.card X) (Fintype.card U) (Fintype.card E))
    (room : 4*l ≤ Fintype.card F) :
    ∃ (T : Finset K) (Y : Type), Finite Y ∧ T.card = 2*l ∧
      ∀ (w : X → J → F) (b : U → E → F),
      ∃ S : RowSystem F K X Y D R T, S.site = p ∧
        S.TransferProperty l (targetMap x a ξ r w e b) := by
  have le : lengthBound (Fintype.card (Family J E)) (Fintype.card (AllSites X U)) = l :=
    (cost_eq X U J E).trans size.symm
  let part : D ⊕ (R ⊕ (U ⊕ U)) ≃ AllSites X U :=
    (Equiv.sumAssoc D R (U ⊕ U)).symm.trans (Equiv.sumCongr p (Equiv.refl _))
  obtain ⟨T,Y,fy,ht,all⟩ :=
    two_readings K card (allSites x a ξ hξ h) (maps r ξ hξ e) part (by rwa [le])
  rw [le] at ht all
  refine ⟨T,(U ⊕ U) ⊕ Y,inferInstance,ht,?_⟩
  intro w b
  obtain ⟨S,_,hs⟩ := all (weights x a ξ r w e b)
  let N := extended x a ξ hξ h r w e b
  let g := added x a ξ e b
  have mid := middle_row x a ξ hξ h r w e b
  have last := last_row x a ξ hξ h r w e b
  refine ⟨hideRows S p,rfl,hide_transfer S p hs (unique_fill N g mid last) ?_⟩
  exact fill_correct N g mid last a (neighbors (finiteSites x) r w)
    (first_row x a ξ hξ h r w e b)

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.cost_eq
#print axioms Andreev.Two.Affine.affine_readings
