import PickCorrect
import InvertibleTime
import MixTime
import TableFold

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {k : ∀ i, Numbering (K i)} {n : I → ℕ}
  {P Q M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)}

/-- Start with no second choices. At each step read the singularity bit on
the trial matrix and replace the bit of the current row. -/
theorem MatrixTime.pick
    (h : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k P)
    (hq : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k Q)
    (hm : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k M)
    (size : WordTime x (fun i => marks (n i))) (field : FieldTime x k) :
    TestTime x (fun i => Numbering.fin (n i)) (fun i => pickRows (P i) (Q i) (M i) (n i)) := by
  let e := fun i => Numbering.fin (n i)
  have dim : SizeTime x e := size
  refine TestTime.fold dim size (fun i => pickRows (P i) (Q i) (M i)) ?_ ?_
  · refine TestTime.build _ dim ?_
    intro J B _ y s v _ _
    exact WordTime.fixed y [truthBit False]
  intro J B _ y s j env index old
  have step : ValueTime y (fun t => e (s t)) j := index
  have len := env.trans (size.reindex s)
  have ft := field.pull s env
  have trial := (h.pull s env).mix (hq.pull s env) (hm.pull s env) len ft
    (index.add (WordTime.fixed y (marks 1))) old
  have bad := (trial.nonsingular len ft).truthNot
  simp only [ne_eq, not_not] at bad
  refine TestTime.build _ (dim.pull s env) ?_
  intro T C _ z u a sub ha
  have eq := ha.eq (step.pull u sub)
  refine (eq.cond (sub.trans (bad.reindex u)) ((old.pull u sub).apply ha)).congr (fun _ => rfl) ?_
  intro t
  simp only [truthBit_iff, pickRows, Fin.ext_iff]
  split <;> rfl

#print axioms MatrixTime.pick

end Andreev.Bit
