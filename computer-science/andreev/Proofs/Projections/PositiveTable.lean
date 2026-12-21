import VerifierSum
import ReadableTable
import ListProjection

namespace Andreev.Cuts

open Andreev.Network Andreev.Projection

variable {K : Type} [Field K] [Fintype K] {n m k : ℕ}

/-- A readable table gives zero, one, or a bit variable at each source cell. -/
theorem verifier_labels (c : RawCircuit n m) (t : ReadableTable K k c.accepted) :
    ∃ u : K × K → Factor ℝ (Fin n × Bool),
      (∀ i, scalar (u i) = 0 ∨ scalar (u i) = 1) ∧ imageNW k u = verifierSum c := by
  classical
  let lists : DG29.NW.LabeledLists t.address (fun x y => t.matrix x y = true) :=
    ⟨t.symbols, t.partition, t.disjoint⟩
  let rep := lists.toRepresentation
    (table := ⟨fun (p : BoundedPolynomial K k) x => p.val.eval x,
      fun x y => t.matrix x y = true⟩) c.accepted t.equiv t.reads
  let u : K × K → Factor ℝ (Fin n × Bool) := fun cell =>
    if rep.marked cell.1 cell.2 then
      if h : ∃ i, rep.address i = cell.1 then
        Sum.inr (Classical.choose h, rep.read (Classical.choose h) cell.2)
      else Sum.inl 1
    else Sum.inl 0
  refine ⟨u, ?_, ?_⟩
  · intro cell
    dsimp only [u]
    split
    · split <;> exact Or.inr rfl
    · exact Or.inl rfl
  · have hcell : (fun cell => asPoly (u cell)) =
        fun cell => rep.cellWeight (fun i b => MvPolynomial.X (i, b)) cell.1 cell.2 := by
      funext cell
      dsimp only [u, Representation.cellWeight]
      split
      · split
        · rfl
        · simp [asPoly]
      · simp [asPoly]
    rw [imageNW, hcell]
    simpa only [RingHom.comp_id, verifierSum, words] using
      nisanWigderson_projection rep (fun _ _ => rfl) (RingHom.id ℝ)

theorem verifier_projection (c : RawCircuit n m) (t : ReadableTable K k c.accepted) :
    PositiveImage K k (verifierSum c) := by
  obtain ⟨u, hu, he⟩ := verifier_labels c t
  refine ⟨u, fun i => ?_, he⟩
  rcases hu i with h | h <;> simp [h]

#print axioms Andreev.Cuts.verifier_labels
#print axioms Andreev.Cuts.verifier_projection

end Andreev.Cuts
