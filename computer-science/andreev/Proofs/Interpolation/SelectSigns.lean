import AdvisedTable
import SignTime
import DetectedRows
import SignMargin
import ResidueSigns
import UnionTime
import PadTime

namespace Andreev.Bit

open Andreev.Signs Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K L : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Field (L i)] {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

/-- Reserve the differences and comparison addresses, then fill up to the exact degree.
The input carries no subset of the field. -/
theorem PlacementTime.signSet (h : PlacementTime x v e z p)
    (field : FieldTime x z) (cap : WordTime x (fun i => marks (k i)))
    (ord : ∀ i, SignOrder (z i))
    (root : ∀ i, 3000 * (Fintype.card (p i).T : ℝ) ≤ Real.sqrt (Fintype.card (K i)))
    (room : ∀ i, 1000 * (Fintype.card (p i).T : ℝ) * Real.sqrt (Fintype.card (K i)) +
      k i ≤ Fintype.card (K i)) (ι : ∀ i, K i →+* L i) (h₂ : ∀ i, (2 : K i) ≠ 0) :
    ∃ U : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ U i) ∧
      TestTime x z (fun i a => a ∈ (U i)ᶜ) ∧
      (∀ i, TestRows (ι i) (6 * Fintype.card (p i).T) (U i)) ∧
      (∀ i t, (p i).addr t ∈ U i) ∧
      ∀ i, k i = (U i)ᶜ.card + 6 * Fintype.card (p i).T := by
  let m (i : I) := Fintype.card (p i).T
  let b (i : I) := 6 * m i
  let R (i : I) := signRows (z i) (2 * b i)
  let A (i : I) := Finset.univ.image (fun a => (p i).addr a)
  have bd (i : I) := sign_margin Fintype.one_lt_card (p i).pos (root i) (room i)
  have pos (i : I) : 0 < 2 * b i :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (p i).pos)
  have source (i : I) := ord i (2 * b i) (pos i) (bd i).1
  have bt : WordTime x (fun i => marks (b i)) :=
    (WordTime.fixed x (marks 6)).mul h.size.order
  have rt : TestTime x z (fun i a => a ∈ R i) :=
    field.signRowsTime ((WordTime.fixed x (marks 2)).mul bt) pos
      (fun i => by rw [Numbering.size_card]; exact (bd i).1)
  have space (i : I) : (R i ∪ A i).card + k i ≤ Fintype.card (K i) := by
    have le : (A i).card ≤ m i :=
      Finset.card_image_le.trans (Finset.card_univ.le)
    have bound := Finset.card_union_le (R i) (A i)
    have hi := (source i).2.1
    have full := (bd i).2.2.2
    dsimp only [R,b,m] at *
    omega
  obtain ⟨U, rows, zeros, sub, eq⟩ :=
    (h.addr.retain h.size field.size rt).padRows field.size cap bt (fun i => (p i).limit) space
  refine ⟨U,rows,zeros,?_,?_,eq⟩
  · intro i
    have ne : (2 : L i) ≠ 0 := by
      simpa using (map_ne_zero (ι i)).mpr (h₂ i)
    have test := detected_rows (ι i) ne (D := b i) (source i).2.2
      ((bd i).2.1.trans_le (source i).1) (bd i).2.2.1
    exact test.mono fun _ hr => sub i (Finset.mem_union.mpr (Or.inl hr))
  · intro i t
    exact sub i (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨t,Finset.mem_univ _,rfl⟩)))

#print axioms PlacementTime.signSet

end Andreev.Bit
