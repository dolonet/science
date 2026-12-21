import CircuitWord
import Compiler
import PolyEqual
import VectorRows

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)} {a j : ∀ i, Fin (s i)}

theorem grid_legal_time (h : WordTime x (fun i => circuitWord (forgetColumn (c i))))
    (hj : WordTime x (fun i => marks (j i).val)) (r : Record) :
    WordTime x (fun i => [truthBit (Legal ((c i).node (j i)) r)]) := by
  let legal : GateTag → Prop
    | .inl _ => r.left = false ∧ r.right = false
    | .inr (.inl b) => r.left = false ∧ r.right = false ∧ r.result = b
    | .inr (.inr (.inl (f₀, f₁))) =>
        r.right = false ∧ r.result = (if r.left then f₁ else f₀)
    | .inr (.inr (.inr (f₀₀, f₀₁, f₁₀, f₁₁))) =>
        r.result = (if r.left then (if r.right then f₁₁ else f₁₀)
          else (if r.right then f₀₁ else f₀₀))
  have tags := circuitWord_tag_time h j hj
  refine (tags.trans (WordTime.map _ (fun t => truthBit (legal t)))).congr (fun _ => rfl) ?_
  intro i
  change [truthBit (legal (gateTag ((c i).node (j i))))] = _
  cases (c i).node (j i) <;> cases r <;> rename_i left right result <;>
    cases left <;> cases right <;> rfl

theorem grid_compare_time (h : WordTime x (fun i => circuitWord (forgetColumn (c i))))
    (ha : WordTime x (fun i => marks (a i).val))
    (hj : WordTime x (fun i => marks (j i).val)) (b : Bool) (r : Record) :
    WordTime x (fun i => [truthBit (Compare (j i) (a i) b r ((c i).node (j i)))]) := by
  let hasLeft : GateTag → Prop
    | .inr (.inr _) => True
    | _ => False
  let hasRight : GateTag → Prop
    | .inr (.inr (.inr _)) => True
    | _ => False
  have tags := circuitWord_tag_time h j hj
  have usesLeft : WordTime x (fun i => [truthBit (hasLeft (gateTag ((c i).node (j i))))]) :=
    tags.trans (WordTime.map _ (fun t => truthBit (hasLeft t)))
  have usesRight : WordTime x (fun i => [truthBit (hasRight (gateTag ((c i).node (j i))))]) :=
    tags.trans (WordTime.map _ (fun t => truthBit (hasRight t)))
  have atLeft := (ha.equal (circuitWord_leftAddress_time h j hj)).ofDecide
  have atRight := (ha.equal (circuitWord_rightAddress_time h j hj)).ofDecide
  have left := (usesLeft.truthAnd atLeft).truthImplies (WordTime.fixed x [truthBit (b = r.left)])
  have right := (usesRight.truthAnd atRight).truthImplies
    (WordTime.fixed x [truthBit (b = r.right)])
  refine (left.truthAnd right).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun t => [t])
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff, truthBit_iff]
  cases e : (c i).node (j i) <;>
    simp [e, hasLeft, hasRight, gateTag, leftAddress, rightAddress, forgetColumn, Compare,
      Fin.ext_iff]

#print axioms Andreev.Bit.grid_legal_time
#print axioms Andreev.Bit.grid_compare_time

end Andreev.Bit
