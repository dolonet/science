import DirectOrder
import DirectBudget
import PanelRowsTime
import TraceGiven

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)} {m s cap r n g : I → ℕ}
  {C : ∀ i, RawCircuit (r i + n i) (g i)}

/-- Direct construction with a programmable prefix, including the empty one. -/
theorem FieldTime.directOrder [∀ i, Algebra Bit (K i)] (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit)
    (ss : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i)
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, 2^40 * s i ≤ 2^m i) (low : ∀ i, 2^40 * s i ≤ cap i)
    (high : ∀ i, 2^40 * s i ≤ Fintype.card (K i) - cap i) :
    ∃ a : ∀ i, TraceTable (K i) (Fin (r i)) (n i) (cap i)
        (fun p y => (C i).accepted (Fin.append (readPins p) y)), DirectOrder x k num a := by
  classical
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  obtain ⟨a, tower, hf, q, f, qt⟩ := h.squareBase card
  letI := a
  letI := tower
  have bounds := fun i => direct_budget (hs i) (wide i) (low i) (high i)
  have big := fun i => (bounds i).1
  have space := fun i => (bounds i).2.1
  have room : ∀ i, 22 * packSlots (networkDepth (s i)) + 5 ≤ m i := by
    intro i
    have := (bounds i).2.2.1
    omega
  have fit (i : I) : 4 * panelLength (s i) (networkDepth (s i)) ≤
      Fintype.card (GaloisField 2 (m i)) := by
    rw [hf i]
    exact (bounds i).2.2.2.1
  have layout := ss.layout hs
  obtain ⟨e,frame⟩ := qt.base.frame hf
    (h.size.squareExponent (fun i => square_power_card (card i))) num
  obtain ⟨T,Y,z,S,rows,prop⟩ := qt.panelRows frame layout big space fit
  letI : ∀ i, Fintype (Y i) := fun i => Fintype.ofEquiv _ (z i).elem
  have gap := fun i => (bounds i).2.2.2.2
  obtain ⟨Z,zeros,hd,hk⟩ := (rows.addressSet h.size).selectZeros h.size caps layout.panelLength
    (fun i => (gap i).1) (fun i => by rw [(prop i).2.1]; exact (gap i).2.1)
  exact rows.directOrder qt frame layout big space room (fun i => (prop i).2.2.2)
    zeros hd hk caps (fun i => (gap i).2.2) rs ns circuit hg
    (fun i => circuit_input_bound (C i) (hg i))

#print axioms FieldTime.directOrder

end Andreev.Bit
