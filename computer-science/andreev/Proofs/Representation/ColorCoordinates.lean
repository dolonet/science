import PowerCoordinates
import ColorSquare

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {p : I → ℕ} [∀ i, Fact (p i).Prime] {f : ∀ i, Polynomial (ZMod (p i))}
  [∀ i, Fact (Irreducible (f i))]

theorem colorCoordinates (monic : ∀ i, (f i).Monic)
    (base : WordTime x (fun i => marks (p i)))
    (degree : WordTime x (fun i => marks (f i).natDegree))
    (order : WordTime x (fun i => marks (Q (f i)))) :
    MatrixTime x (fun i => Numbering.ofEquiv (index (f i) (monic i)))
      (fun i => Numbering.fin (f i).natDegree)
      (fun i => Numbering.ofEquiv (primeIndex (p i)))
      (fun i a j => (AdjoinRoot.powerBasisAux' (monic i)).equivFun a j) := by
  let coords i := (AdjoinRoot.powerBasisAux' (monic i)).equivFun
  refine MatrixTime.build _ order degree base ?_
  intro J B _ y s a j env ha hj
  let rank (t : J) : Fin (Q (f (s t))) := (index (f (s t)) (monic (s t))).symm (a t)
  have read := WordTime.representativeCoeff (p := fun t => p (s t))
    (d := fun t => (f (s t)).natDegree) (j := fun t => (j t).val) rank
    (env.trans (base.reindex s)) (env.trans (degree.reindex s))
    (env.trans (order.reindex s)) ha hj
  refine read.congr (fun _ => rfl) ?_
  intro t
  change marks ((polyRep (f (s t)).natDegree (rank t)).coeff (j t).val).val =
    marks (coords (s t) (a t) (j t)).val
  have coord : coords (s t) (a t) =
      DG285.Membership.FieldInput.digits (p (s t)) (f (s t)).natDegree (rank t) := by
    calc
      coords (s t) (a t) = coords (s t) (index (f (s t)) (monic (s t)) (rank t)) :=
        congrArg (coords (s t)) ((index (f (s t)) (monic (s t))).apply_symm_apply (a t)).symm
      _ = _ := (coords (s t)).apply_symm_apply _
  rw [polyRep_coeff, coord]

#print axioms colorCoordinates

end Andreev.Bit
