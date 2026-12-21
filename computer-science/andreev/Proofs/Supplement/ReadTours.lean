import WeightedLabels
import SimpleWeights
import TourPolynomial

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts
open scoped BigOperators

open Andreev.Network Andreev.Projection DG29.NW MvPolynomial
open scoped Classical

theorem simple_weighted_labels {K R V : Type} [Field K] [Fintype K] [Field R] {k n s : ℕ}
    (c : RawCircuit n s) (t : ReadableTable K k c.accepted) (a : Fin n → Bool → Option V) :
    SimpleProjection R (nisanWigderson K R k)
      (∑ x : {x // c.accepted x}, ∏ i, simpleWeight R (a i (x.val i))) := by
  let lists : LabeledLists t.address (fun x y => t.matrix x y = true) :=
    ⟨t.symbols, t.partition, t.disjoint⟩
  let rep := lists.toRepresentation
    (table := ⟨fun (p : BoundedPolynomial K k) x => p.val.eval x,
      fun x y => t.matrix x y = true⟩) c.accepted t.equiv t.reads
  let weight := fun i b => simpleWeight R (a i b)
  refine ⟨fun cell => rep.cellWeight weight cell.1 cell.2, ?_, ?_⟩
  · intro cell
    dsimp only [Representation.cellWeight]
    split
    · split
      · rename_i h
        cases e : a (Classical.choose h) (rep.read (Classical.choose h) cell.2) with
        | none =>
          right
          left
          simp [weight, e, simpleWeight]
        | some v =>
          right
          right
          exact ⟨v, by simp [weight, e, simpleWeight]⟩
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · letI := boundedPolynomialFintype (E := K) k
    simpa only [Table.graphSum, Table.wordWeight, nisanWigderson, map_sum, map_prod,
      MvPolynomial.eval₂Hom_X'] using rep.projection_identity weight

open DG285.HCProjection

theorem projection_from_tours {K R V Z : Type} [Field K] [Fintype K] [Field R]
    [Fintype V] [DecidableEq V] [Fintype Z] {k n s : ℕ} (root : V)
    (c : RawCircuit n s) (t : ReadableTable K k c.accepted)
    (layout : Arc V ⊕ Z ≃ Fin n) (acceptedTours : {x // c.accepted x} ≃ Tours root)
    (read : ∀ (x : {x // c.accepted x}) u w,
      x.val (layout (.inl (u,w))) = decide ((acceptedTours x).val u = w)) :
    SimpleProjection R (nisanWigderson K R k) (hamiltonianPolynomial root R) := by
  let a : Fin n → Bool → Option (Arc V) := fun i b =>
    match layout.symm i with
    | .inl edge => if b then some edge else none
    | .inr _ => none
  have proj := simple_weighted_labels (R := R) c t a
  rw [tour_polynomial, words]
  convert proj using 1
  refine (Fintype.sum_equiv acceptedTours _ _ ?_).symm
  intro x
  calc
    (∏ i : Fin n, simpleWeight R (a i (x.val i))) =
        ∏ j : Arc V ⊕ Z, simpleWeight R (a (layout j) (x.val (layout j))) :=
      (layout.prod_comp _).symm
    _ = ∏ e : Arc V, simpleWeight R (a (layout (.inl e)) (x.val (layout (.inl e)))) := by
      rw [Fintype.prod_sum_type]
      simp [a, simpleWeight]
    _ = ∏ v : V, (MvPolynomial.X (v, (acceptedTours x).val v) : MvPolynomial (Arc V) R) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro u _
      rw [Finset.prod_eq_single ((acceptedTours x).val u)]
      · simp [read, a, simpleWeight]
      · intro w _ hw
        have hne : (acceptedTours x).val u ≠ w := Ne.symm hw
        simp [read, a, simpleWeight, hne]
      · simp

#print axioms simple_weighted_labels
#print axioms projection_from_tours

end Andreev.ShortTour
