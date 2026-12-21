import GraphTable
import BuildSquare
import ReadMap
import MatrixTime
import MappedEval

namespace Andreev.Bit

open DG285.Membership.FieldInput

/-- Coordinates in the power basis of the specified monic modulus. -/
noncomputable def BuildInput.coords (i : BuildInput) :
    AdjoinRoot i.f ≃ₗ[ZMod i.p] (Fin i.f.natDegree → ZMod i.p) :=
  (AdjoinRoot.powerBasisAux' i.monic).equivFun

theorem BuildInput.degreeTime : WordTime BuildInput.word (fun i => marks i.f.natDegree) :=
  (WordTime.self BuildInput.word).right.right.left.right.left

/-- Tabulate the prime-field coordinates of all residues in numbered order. -/
theorem BuildInput.coordinateTime :
    MatrixTime BuildInput.word BuildInput.number (fun i => Numbering.fin i.f.natDegree)
      (fun i => Numbering.ofEquiv (primeIndex i.p)) (fun i a j => i.coords a j) := by
  refine MatrixTime.build _ BuildInput.field_time.size BuildInput.degreeTime
    BuildInput.prime_time.size ?_
  intro J B _ y s a j env ha hj
  let rank (t : J) : Fin (Q (s t).f) := ((s t).number.rank (a t))
  have read := WordTime.representativeCoeff (p := fun t => (s t).p)
    (d := fun t => (s t).f.natDegree) (j := fun t => (j t).val) rank
    (env.trans (BuildInput.prime_time.size.reindex s))
    (env.trans (BuildInput.degreeTime.reindex s))
    (env.trans (BuildInput.field_time.size.reindex s)) ha hj
  refine read.congr (fun _ => rfl) ?_
  intro t
  change marks ((polyRep (s t).f.natDegree (rank t)).coeff (j t).val).val =
    marks ((s t).coords (a t) (j t)).val
  have coord : (s t).coords (a t) =
      DG285.Membership.FieldInput.digits (s t).p (s t).f.natDegree (rank t) := by
    calc
      (s t).coords (a t) = (s t).coords (index (s t).f (s t).monic (rank t)) :=
        congrArg (s t).coords ((index (s t).f (s t).monic).apply_symm_apply (a t)).symm
      _ = _ := (s t).coords.apply_symm_apply _
  rw [polyRep_coeff, coord]

#print axioms BuildInput.coords
#print axioms BuildInput.degreeTime
#print axioms BuildInput.coordinateTime

end Andreev.Bit
