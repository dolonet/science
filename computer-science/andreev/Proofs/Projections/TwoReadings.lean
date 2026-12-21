import Neighbors
import CrossChoice
import PlainChoice
import MatrixInvolution

namespace Andreev.Two

open Finset DG29.TraceControls

variable {F K X J D R : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

theorem Geometry.settings (g : Geometry q x r) (w : X → J → F) :
    ∃ s : Settings q X J, s.Implements g (neighbors x r w) := by
  classical
  obtain ⟨β,hβ⟩ := q.exists_nonfixed
  obtain ⟨d,hd,v,hv⟩ := g.cross_choice hβ w
  obtain ⟨u,hu⟩ := g.plain_choice v
  let s : Settings q X J := ⟨β,hβ,d,hd,v,u⟩
  refine ⟨s,s.implements_of_entries g (A := target x r w) ?_ (fun _ _ => rfl)⟩
  intro i y
  have cancel : (∑ a, s.directTerm g i y a) +
      (∑ p, algebraMap F K (s.localTerm g i y p)) = 0 := hu i y
  have realize (j : J) : (∑ a, s.crossTerm g i y (j,a)) =
      if (r j).act (x i) = x y then w i j else 0 := hv i y j
  unfold Settings.entry
  simp only [map_add,sum_add_distrib]
  rw [← add_assoc,cancel,zero_add,← map_sum,Fintype.sum_prod_type]
  simp only [realize,target]

/-- Every admissible geometry works. Its addresses can be fixed before the weights. -/
theorem Geometry.realizes (g : Geometry q x r) (e : D ⊕ R ≃ X) (w : X → J → F) :
    ∃ s : Settings q X J, (s.rows g e).TransferProperty
      (lengthBound (Fintype.card J) (Fintype.card X)) (neighbors x r w) := by
  obtain ⟨s,h⟩ := g.settings w
  exact ⟨s,s.transfer_of_implements g e h⟩

/-- Two readings in every characteristic. The auxiliary symbol tests are nonzero.
The second reading is not assumed in the uniqueness clause. -/
theorem two_readings (K : Type) [Field K] [Algebra F K] [Fintype K]
    (card : Fintype.card K = Fintype.card F ^ 2)
    (x : X ↪ Option F) (r : J → Reflection F) (e : D ⊕ R ≃ X)
    (room : 4 * lengthBound (Fintype.card J) (Fintype.card X) ≤ Fintype.card F) :
    ∃ (T : Finset K) (Y : Type), Finite Y ∧
      T.card = 2 * lengthBound (Fintype.card J) (Fintype.card X) ∧
      ∀ w : X → J → F, ∃ S : RowSystem F K X Y D R T, S.site = e ∧
        S.TransferProperty (lengthBound (Fintype.card J) (Fintype.card X)) (neighbors x r w) := by
  classical
  obtain ⟨q⟩ := squareField (F := F) (K := K) card
  obtain ⟨g⟩ := geometry q x r room
  letI := g.auxFinite
  refine ⟨g.T,g.Aux,inferInstance,by rw [g.T_size,g.size],?_⟩
  intro w
  obtain ⟨s,h⟩ := g.realizes e w
  exact ⟨s.rows g e,rfl,h⟩

#print axioms Geometry.settings
#print axioms Geometry.realizes
#print axioms two_readings

end Andreev.Two
