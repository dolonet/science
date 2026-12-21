import StorageForward
import TakeSubset
import ImageRows

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} [∀ i, Fintype (K i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (K i)] {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Numbering (T i)} {y : ∀ i, T i → K i}
  {k D : I → ℕ} {U : ∀ i, Finset (K i)}

/-- Retain all selected and addressed rows and choose padding from their complement. -/
theorem TestTime.retainLinear (sel : TestTime x z (fun i a => a ∈ U i))
    (size : SizeTime x z) (rows : SizeTime x t) (addr : MapTime x t z y)
    (cap : WordTime x (fun i => marks (k i))) (deg : WordTime x (fun i => marks (D i)))
    (room : ∀ i, (U i).card + Fintype.card (T i) + k i ≤ Fintype.card (K i))
    (hd : ∀ i, D i ≤ k i) :
    ∃ V Z : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ V i) ∧
      TestTime x z (fun i a => a ∈ Z i) ∧ (∀ i a, y i a ∈ V i) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i, Disjoint (V i) (Z i)) ∧
      ∀ i, k i = (Z i).card + D i := by
  let V (i : I) := U i ∪ Finset.univ.image (y i)
  have image := addr.imageSet rows size
  have keep : TestTime x z (fun i a => a ∈ V i) := by
    refine TestTime.build _ size ?_
    intro J B _ w s a env ha
    simpa only [V, Finset.mem_union] using
      ((sel.pull s env).apply ha).truthOr ((image.pull s env).apply ha)
  have eligible : TestTime x z (fun i a => a ∈ (V i)ᶜ) := by
    refine TestTime.build _ size ?_
    intro J B _ w s a env ha
    simpa only [Finset.mem_compl] using ((keep.pull s env).apply ha).truthNot
  have capacity (i : I) : k i - D i ≤ ((V i)ᶜ).card := by
    have himage : (Finset.univ.image (y i)).card ≤ Fintype.card (T i) :=
      Finset.card_image_le
    have hunion : (V i).card ≤ (U i).card + (Finset.univ.image (y i)).card :=
      Finset.card_union_le _ _
    rw [Finset.card_compl]
    have hroom := room i
    omega
  obtain ⟨Z, hz, sub, card⟩ := eligible.takeSubset size (cap.sub deg) capacity
  refine ⟨V, Z, keep, hz, ?_, ?_, ?_, ?_⟩
  · intro i a
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (y i) (Finset.mem_univ a))
  · intro i a ha
    exact Finset.mem_union_left _ ha
  · intro i
    exact Finset.disjoint_left.mpr fun _ hv hmem => Finset.mem_compl.mp (sub i hmem) hv
  · intro i
    rw [card, Nat.sub_add_cancel (hd i)]

#print axioms TestTime.retainLinear

end Andreev.Bit
