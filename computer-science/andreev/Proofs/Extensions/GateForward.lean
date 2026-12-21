import GateSpec
import GateVectorTime
import PacketForward
import PadCoefficients
import SingleTime

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Bit Andreev.Network Andreev.Unroll DG285.Grid

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {n s r cap : I → ℕ}
  {q : ∀ i, Extension (F i) (K i) (r i)} {a : ∀ i, Sites (q i) (Fin (s i))}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)} {t : ∀ i, Tune (q i)}
  {u : ∀ i, F i} {c : ∀ i, Circuit (n i) (s i)}
  {S : ∀ i, Setting (b i) (g i) (t i) (mat (c i) (u i))}
  {Z : ∀ i, Finset (K i)} {acc : ∀ i, (Fin (n i) → Bool) → Prop}
  {T : ∀ i, ReadableTable (K i) (cap i) (acc i)}

open DG29.TraceControls

/-- Compute the padded coefficient tape from an accepting circuit input. -/
theorem forward_time (h : SettingClock x (fun i => Numbering.fin (s i)) f k S)
    (gate : GridCircuitTime x c) (zeros : TestTime x k (fun i z => z ∈ Z i))
    (spec : ∀ i, Spec (S i) (Z i) (T i)) (hc : WordTime x (fun i => marks (cap i)))
    (hk : ∀ i, (Z i).card + (g i).A.card = cap i + 1)
    (small : ∀ i, cap i < Fintype.card (K i)) (d : ∀ i, {w // acc i w})
    (bits : WordTime x (fun i => List.ofFn (d i).val)) :
    WordTime x (fun i => bitTape (k i).elem (forwardPoly (T i) (d i))) := by
  let values (i : I) := vector (F i) (eval (c i) (d i).val)
  let U (i : I) : Poly (K i) (g i).A.card :=
    ⟨(S i).poly (values i), ((S i).poly_fits (values i)).1⟩
  have coeff := h.forward (gate.vector h.nodes.field.base bits)
  exact h.nodes.field.ext.padCoefficients zeros hc h.nodes.count
    (fun i => positive (g i)) hk small U (fun i => forwardPoly (T i) (d i))
    (fun i => (spec i).back (d i)) coeff

#print axioms Andreev.MatrixGate.forward_time

end Andreev.MatrixGate
