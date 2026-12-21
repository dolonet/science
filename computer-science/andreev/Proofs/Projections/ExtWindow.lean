import DegreeWindow
import ProjectionRange

namespace Andreev.Network

open DG29.NW Andreev.Projection

/-- Formula VNP membership and a nonuniform HC projection in a degree window
over powers of a fixed prime. -/
theorem ext_NW_HC_window (p : ℕ) [Fact p.Prime] (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (Fintype.card (extIndex p j)) < Fintype.card (extIndex p j))
    (window : DegreeWindow (fun j => Fintype.card (extIndex p j)) k) :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R k) ∧
    PProjection (ExtNW p R k) (HC R) := by
  refine ⟨?_, ?_⟩
  · apply extension_vnp p R (fun j => k (Fintype.card (extIndex p j)))
    intro j
    rw [← extIndex_card]
    exact hk j
  · obtain ⟨C, d, indices⟩ := window_indices
      (fun j => (Nat.le_add_right j 3).trans (power_bound p j).1) window
    refine ⟨C, d, fun i => ?_⟩
    obtain ⟨j, small, room⟩ := indices i
    exact ⟨j, small, cycle_room R (extIndex p j) i _ (hk j) room⟩

theorem ext_transfer_HC_window (p : ℕ) [Fact p.Prime] {R : Type} [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (Fintype.card (extIndex p j)) < Fintype.card (extIndex p j))
    (window : DegreeWindow (fun j => Fintype.card (extIndex p j)) k)
    {A : ℕ → Type} {f : ∀ i, MvPolynomial (A i) R} (h : PProjection (HC R) f) :
    PProjection (ExtNW p R k) f :=
  (ext_NW_HC_window p R k hk window).2.trans h

#print axioms Andreev.Network.ext_NW_HC_window
#print axioms Andreev.Network.ext_transfer_HC_window

end Andreev.Network
