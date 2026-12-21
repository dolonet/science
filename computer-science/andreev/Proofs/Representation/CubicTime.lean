import CharNormalize
import LeadingTime
import CubicFactors
import MapPrime

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} [∀ i, Field (E i)] {z : ∀ i, Numbering (E i)}
  {a t u : ∀ i, E i}

/-- Evaluate one member of the cubic pencil using the field tables. -/
theorem FieldTime.evalCubic (h : FieldTime x z) (ha : ValueTime x z a)
    (ht : ValueTime x z t) (hu : ValueTime x z u) :
    ValueTime x z (fun i => (Q (a i) (t i)).eval (u i)) := by
  have two := WordTime.fixed x (marks 2)
  have three := WordTime.fixed x (marks 3)
  have hthree : ValueTime x z (fun _ => 3) := by
    simpa only [Nat.cast_ofNat] using h.natCast three
  simpa only [eval_Q] using
    h.sub
      (h.add (h.sub (h.pow hu three) (h.mul (h.mul hthree (h.pow ha two)) hu)) (h.pow ha three))
      (h.mul ht (h.mul hu (h.sub hu ha)))

/-- Test a cubic pencil member by checking that every field element is a nonroot. -/
theorem FieldTime.cubicIrred (h : FieldTime x z) (ha : ValueTime x z a) :
    TestTime x z (fun i t => Irreducible (Q (a i) t)) := by
  refine TestTime.build _ h.size ?_
  intro J B _ y s t env ht
  have field := h.pull s env
  have coefficients := ha.pull s env
  have nonroot : TestTime y (fun j => z (s j))
      (fun j u => (Q (a (s j)) (t j)).eval u ≠ 0) := by
    refine TestTime.build _ field.size ?_
    intro L C _ w r u env' hu
    have ops := field.pull r env'
    exact ((ops.evalCubic (coefficients.pull r env') (ht.pull r env') hu).eq ops.zero).truthNot
  refine (nonroot.all field.size).congr (fun _ => rfl) ?_
  intro j
  congr 2
  apply propext
  constructor
  · exact irreducible_Q_of_no_root
  · intro hirred u heval
    have hd := degree_eq_one_of_irreducible_of_root hirred (show IsRoot _ u from heval)
    rw [degree_Q] at hd
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hd

#print axioms FieldTime.evalCubic
#print axioms FieldTime.cubicIrred

end Andreev.Bit
