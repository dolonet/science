import PositiveTable
import Consequences

namespace Andreev.VNP

open DG29.NW Andreev.Network Andreev.Projection MvPolynomial
open scoped Classical

/-- A readable table projects onto the sum of products of literal labels. -/
theorem weighted_labels {K R V : Type} [Field K] [Fintype K] [Field R] {k n m : ℕ}
    (c : RawCircuit n m) (t : ReadableTable K k c.accepted)
    (a : Fin n → Bool → MvPolynomial V R)
    (ha : ∀ i b, (∃ r : R, a i b = C r) ∨ ∃ v, a i b = X v) :
    IsProjection (nisanWigderson K R k)
      (∑ x : Fin n → Bool, if c.accepted x then ∏ i, a i (x i) else 0) := by
  let lists : LabeledLists t.address (fun x y => t.matrix x y = true) :=
    ⟨t.symbols, t.partition, t.disjoint⟩
  let rep := lists.toRepresentation
    (table := ⟨fun (p : BoundedPolynomial K k) x => p.val.eval x,
      fun x y => t.matrix x y = true⟩) c.accepted t.equiv t.reads
  have hlabels : IsProjection (nisanWigderson K R k)
      (∑ x : {x // c.accepted x}, ∏ i, (X (i, x.val i) : MvPolynomial (Fin n × Bool) R)) := by
    refine ⟨fun cell => rep.cellWeight (fun i b => X (i, b)) cell.1 cell.2, ?_, ?_⟩
    · intro cell
      dsimp only [Representation.cellWeight]
      split
      · split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl ⟨1, map_one C |>.symm⟩
      · exact Or.inl ⟨0, map_zero C |>.symm⟩
    · simpa only [RingHom.comp_id] using
        nisanWigderson_projection rep (fun _ _ => rfl) (RingHom.id R)
  apply hlabels.trans
  refine ⟨fun i => a i.1 i.2, fun i => ha i.1 i.2, ?_⟩
  simp only [map_sum, map_prod, eval₂Hom_X']
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter c.accepted)
    (fun x => by simp) (fun x => ∏ i, a i (x i))).symm

#print axioms Andreev.VNP.weighted_labels

end Andreev.VNP
