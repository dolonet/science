import SplitTraceTime
import PairedTraceTime
import CopyDelta
import OrientedTime
import CopyTests
import SelectAnchor
import ExtensionTable
import ChooseFactors

namespace Andreev.Bit

open Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Andreev.Network.Graph (V i) (E i) (D i)} {k : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)} {U : ∀ i, Finset (K i)}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] {w : ∀ i, Numbering (F i)}
  {ι : ∀ i, K i →+* F i}

/-- Select the character, cubic factors and anchor for a placed graph in the
non-split case, then compute the paired trace over the base field. -/
theorem PlacementTime.pairedTrace (time : PlacementTime x v e z p) (graph : GraphTime x v e d H)
    (field : FieldTime x z) (size : ∀ i, 2 * Fintype.card (K i) ≤ 3 * (U i).card)
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 2)
    (large : FieldTime x w) (embed : MapTime x z w (fun i a => ι i a))
    (hE : ∀ i, Fintype.card (F i) = Fintype.card (K i) ^ 2) :
    ∃ a : ∀ i, TraceData (ι i) (fun u => (p i).addr u) (p i).atAnchor
      (p i).space (p i).pin (U i) (6 * Fintype.card (p i).T),
      TraceTime x z w (fun i => (p i).t) a := by
  have divides (i : I) : 3 ∣ Fintype.card (F i) - 1 := by
    have rem := hq i
    have hs : Fintype.card (F i) % 3 = 1 := by
      rw [hE i, pow_two, Nat.mul_mod, rem]
    omega
  have h₂' (i : I) : (2 : F i) ≠ 0 := by
    intro hz
    apply h₂ i
    apply (ι i).injective
    simpa only [map_ofNat, map_zero] using hz
  let left (i : I) := (p i).left.map (ι i)
  let right (i : I) := (p i).right.map (ι i)
  have addr := embed.comp time.addr time.size field.size large.size
  have anchor := time.anchor graph
  obtain ⟨χ, char, kernel, one⟩ := large.cubicCharacter divides
  obtain ⟨B, basis⟩ := large.factors char time.size addr anchor left right
    (embed.apply large.size time.left.coeff) (embed.apply large.size time.right.coeff)
    divides kernel
  obtain ⟨g, unit, label, hg, hgi⟩ := char.nonsplitAnchor large one
    (time.pinDifference graph) (fun i => (p i).pin_ne) field.size.order hE hq
  exact TraceTime.paired field.size large embed time.size time.addr anchor basis char unit label
    hE hq hg hgi h₂' (fun i => Nat.mul_pos (by decide) (p i).pos)
    (fun i => Nat.mul_le_mul_left 6 (B i).size.le) (fun i => (p i).small) size

#print axioms PlacementTime.pairedTrace

end Andreev.Bit
