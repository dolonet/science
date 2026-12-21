import RouteGraph
import OrbitSide
import GraphBounds
import PlacementGoal

namespace Andreev.Routing

open Andreev.Network Andreev.Comparison Andreev.CubicFiber

/-- A placement with finite addresses and representatives for every used orbit.
The two images of the retained addresses define the vertex sets. -/
theorem field_placement {V E I : Type} [Fintype V] [Fintype E] (H : Graph V E I)
    (K : Type) [Field K] [Fintype K] {L k : ℕ} (hl : 1 ≤ L) (hlen : Fintype.card K ≤ 2^L)
    (hq : (1000000 * (Fintype.card V + Fintype.card E + 1) * L)^2 ≤ Fintype.card K)
    (hk : 1000000 * (Fintype.card V + Fintype.card E + 1) * L ≤ k) :
    5 ≤ Fintype.card K ∧
    ∃ (Y Z T : Type) (_ : Fintype Y) (_ : Fintype Z) (_ : Fintype T) (x : T ↪ K)
      (left : SideData (I := Y) x) (right : SideData (I := Z) x)
      (_ : CopyMap H (tail left.i Z) (head Y right.i)),
      0 < Fintype.card T ∧ Fintype.card T ≤ Fintype.card (Port E) * (2 * (34*L + 1)) ∧
      6 * Fintype.card T ≤ k ∧
      (200 : ℝ) * (↑(6 * Fintype.card T : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K) := by
  classical
  obtain ⟨h5,hw,hn,hs,scale⟩ := graph_bounds (V := V) (E := E) hl hq hk
  obtain ⟨c,S,r,hc,_,ht⟩ := Andreev.Word.route_table K hl hlen hw
  obtain ⟨F,hF,hsize,good,⟨copy⟩⟩ := route_graph H ht hc (by omega) hn hs
  obtain ⟨hd,hsmall⟩ := scale F.card hsize
  have sm : (100 : ℝ) * (↑(3 * F.card : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K) := by
    push_cast at hsmall ⊢
    linarith
  have exists_y (i : ↥F) : ∃ z, i.val = some z ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ c ∧
      tau 1 z ≠ z ∧ tau c z ≠ z := good _ i.property
  choose y hy zero one pole move₁ movec using exists_y
  have inj : Function.Injective y := by
    intro i j h
    exact Subtype.ext ((hy i).trans ((congrArg some h).trans (hy j).symm))
  let x : ↥F ↪ K := ⟨y,inj⟩
  obtain ⟨left,hlft⟩ := orbit_side one_ne_zero F x hy
    (fun i => ⟨zero i,one i,move₁ i⟩) hF sm
  obtain ⟨right,hrgt⟩ := orbit_side hc F x hy
    (fun i => ⟨zero i,pole i,movec i⟩) hF sm
  have placed : CopyMap H (tail left.i _) (head _ right.i) := by
    rw [hlft,hrgt]
    exact copy
  refine ⟨h5, ↥(F.image (orb 1)), ↥(F.image (orb c)), ↥F, inferInstance, inferInstance,
    inferInstance, x, left, right, placed, ?_⟩
  rw [Fintype.card_coe]
  exact ⟨hF,hsize,hd,hsmall⟩

#print axioms field_placement

end Andreev.Routing
