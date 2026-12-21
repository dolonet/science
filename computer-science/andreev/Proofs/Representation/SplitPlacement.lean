import SplitTraceTime
import PairedTraceTime
import CopyDelta
import OrientedTime
import CopyTests
import SelectAnchor
import ExtensionTable
import ChooseFactors

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Andreev.Network.Graph (V i) (E i) (D i)} {k : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)} {U : ∀ i, Finset (K i)}

/-- Construct the split trace and its evaluation tables over the placed graph's field. -/
theorem PlacementTime.splitTrace (time : PlacementTime x v e z p) (graph : GraphTime x v e d H)
    (field : FieldTime x z) (size : ∀ i, 2 * Fintype.card (K i) ≤ 3 * (U i).card)
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 1) :
    ∃ a : ∀ i, TraceData (RingHom.id (K i)) (fun u => (p i).addr u) (p i).atAnchor
      (p i).space (p i).pin (U i) (6 * Fintype.card (p i).T),
      TraceTime x z z (fun i => (p i).t) a := by
  have divides (i : I) : 3 ∣ Fintype.card (K i) - 1 := by
    refine ⟨Fintype.card (K i) / 3, ?_⟩
    have rem := hq i
    omega
  obtain ⟨χ, char, kernel, one⟩ := field.cubicCharacter divides
  have anchor := time.anchor graph
  obtain ⟨basis, basisTime⟩ := field.factors char time.size time.addr anchor
    (fun i => (p i).left) (fun i => (p i).right) time.left.coeff time.right.coeff divides kernel
  obtain ⟨g, unit, label, neInv⟩ := char.splitAnchor field one (time.pinDifference graph)
    (fun i => (p i).pin_ne)
  exact TraceTime.split field time.size time.addr anchor basisTime char unit label neInv h₂
    (fun i => Nat.mul_pos (by decide) (p i).pos)
    (fun i => Nat.mul_le_mul_left 6 (basis i).size.le)
    (fun i => (p i).small) size

#print axioms PlacementTime.splitTrace

end Andreev.Bit
