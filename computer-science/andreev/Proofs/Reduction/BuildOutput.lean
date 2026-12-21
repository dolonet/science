import BuildInput
import ExtensionOps
import MonicInput

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput Polynomial

/-- Shift the representation by the polynomial of the accepted all-zero input. -/
theorem BuildTime.offset {w : Construction} {I : Type*} {X : Type} [Fintype X]
    {x : I → List X} (h : BuildTime w) (f : I → BuildInput)
    (env : WordTime x (fun j => (f j).word))
    (hzero : ∀ j, (f j).c.accepted (zeroAssignment _)) :
    WordTime x (fun j => List.ofFn (offsetMatrix (index (f j).f (f j).monic)
      (entries (index (f j).f (f j).monic) (w (f j)))
      (forwardPoly (w (f j)) ⟨zeroAssignment _, hzero j⟩))) := by
  letI : ∀ j, Fact (f j).p.Prime := fun j => (f j).hp
  letI : ∀ j, Fact (Irreducible (f j).f) := fun j => (f j).irr
  let e (j : I) := index (f j).f (f j).monic
  let witness (j : I) : (i : BuildInput) × {b // i.c.accepted b} :=
    ⟨f j, ⟨zeroAssignment _, hzero j⟩⟩
  have circuit : WordTime x (fun j => circuitWord (f j).c) := env.left
  have inputCount := circuitWord_inputCount_time circuit
  have zeros : WordTime x (fun j => List.ofFn (zeroAssignment (f j).n)) :=
    WordTime.tabulate (fun j => zeroAssignment (f j).n) inputCount
      (WordTime.fixed _ [false])
  have coeffs := (env.pair zeros).trans (h.forward.reindex witness)
  have matrix := env.trans (h.cells.reindex f)
  have base : WordTime x (fun j => marks (f j).p) := env.right.right.left.left
  have degree : WordTime x (fun j => marks (f j).f.natDegree) :=
    env.right.right.left.right.left
  have lower : WordTime x (fun j => numericTable (lowerArray (f j).f)) :=
    env.right.right.left.right.right
  have order : WordTime x (fun j => marks (Q (f j).f)) := env.right.right.right.left
  have cap : WordTime x (fun j => marks (f j).k) := env.right.right.right.right
  have zero : WordTime x (fun j => marks ((e j).symm 0).val) :=
    (WordTime.fixed x (marks 0)).congr (fun _ => rfl) (fun j => by
      dsimp only [e]
      rw [index_zero])
  have modulus := PolyCost.ofMonic (fun j => (f j).monic) base degree lower
  have ops := WordTime.extensionOps (fun j => (f j).monic) modulus base degree order
  exact WordTime.offsetMatrix_time e (fun j => forwardPoly (w (f j)) (witness j).2)
    order cap zero ops.left ops.right coeffs matrix

#print axioms BuildTime.offset

end Andreev.Bit
