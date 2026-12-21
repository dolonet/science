import WidePull
import SingleWord
import BuildOutput

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput Polynomial

/-- Shift the wide table by the polynomial of the accepted all-zero input. -/
theorem WideInput.Timed.shifted {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {f : I → WideInput} {w : ∀ i, (f i).Table}
    (h : WideInput.Timed x f w) (env : WordTime x (fun i => (f i).raw))
    (hzero : ∀ i, (f i).a.c.accepted (zeroAssignment _)) :
    WordTime x (fun i => List.ofFn (offsetMatrix (index (f i).a.f (f i).a.monic)
      (entries (index (f i).a.f (f i).a.monic) (w i))
      (forwardPoly (w i) ⟨zeroAssignment _, hzero i⟩))) := by
  letI : ∀ i, Fact (f i).a.p.Prime := fun i => (f i).a.hp
  letI : ∀ i, Fact (Irreducible (f i).a.f) := fun i => (f i).a.irr
  let e (i : I) := index (f i).a.f (f i).a.monic
  let witness (i : I) : WideInput.Accepted f := ⟨i, ⟨zeroAssignment _, hzero i⟩⟩
  have circuit : WordTime x (fun i => circuitWord (f i).a.c) := env.left
  have inputCount := circuitWord_inputCount_time circuit
  have zeros : WordTime x (fun i => List.ofFn (zeroAssignment (f i).a.n)) :=
    WordTime.tabulate (fun i => zeroAssignment (f i).a.n) inputCount
      (WordTime.fixed _ [false])
  have coeffs := ((WordTime.self x).pair zeros).trans (h.forward.reindex witness)
  have base : WordTime x (fun i => marks (f i).a.p) := env.right.right.left.left
  have degree : WordTime x (fun i => marks (f i).a.f.natDegree) :=
    env.right.right.left.right.left
  have lower : WordTime x (fun i => numericTable (lowerArray (f i).a.f)) :=
    env.right.right.left.right.right
  have order : WordTime x (fun i => marks (Q (f i).a.f)) := env.right.right.right.left
  have cap : WordTime x (fun i => marks (f i).cap) := env.right.right.right.right
  have zero : WordTime x (fun i => marks ((e i).symm 0).val) :=
    (WordTime.fixed x (marks 0)).congr (fun _ => rfl) (fun i => by
      dsimp only [e]
      rw [index_zero])
  have modulus := PolyCost.ofMonic (fun i => (f i).a.monic) base degree lower
  have ops := WordTime.extensionOps (fun i => (f i).a.monic) modulus base degree order
  exact WordTime.offsetMatrix_time e (fun i => forwardPoly (w i) (witness i).2)
    order cap zero ops.left ops.right coeffs h.cells

#print axioms WideInput.Timed.shifted

end Andreev.Bit
