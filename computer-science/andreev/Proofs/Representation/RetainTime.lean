import TakeSubset
import PadRows

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (T i)]
  {z : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)}
  {y : ∀ i, T i → K i} {k D : I → ℕ}

/-- Choose the forced zeros outside every comparison address. -/
theorem FieldTime.retainedRows (field : FieldTime x z) (rows : SizeTime x t)
    (addr : MapTime x t z y) (cap : WordTime x (fun i => marks (k i)))
    (deg : WordTime x (fun i => marks (D i))) (hk : ∀ i, k i ≤ Fintype.card (K i) / 3)
    (hD : ∀ i, 0 < D i) (hd : ∀ i, D i ≤ k i)
    (hn : ∀ i, 6 * (Fintype.card (T i) - 1) ≤ D i) :
    ∃ U Z : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ U i) ∧
      TestTime x z (fun i a => a ∈ Z i) ∧ (∀ i a, y i a ∈ U i) ∧
      (∀ i, Disjoint (U i) (Z i)) ∧ (∀ i, k i = (Z i).card + D i) ∧
      ∀ i, 2 * Fintype.card (K i) ≤ 3 * (U i).card := by
  let S (i : I) := (Finset.univ.image (y i))ᶜ
  have eligible : TestTime x z (fun i a => a ∈ S i) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s a env ha
    have test : TestTime w (fun j => t (s j)) (fun j r => y (s j) r = a j) := by
      refine TestTime.build _ (rows.pull s env) ?_
      intro M G _ v l r en hr
      have f := (field.pull s env).pull l en
      exact (((addr.pull s env).pull l en).apply f.size hr).eq (ha.pull l en)
    simpa only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] using
      (test.any (rows.pull s env)).truthNot
  have room (i : I) : k i - D i ≤ (S i).card := by
    have ha : (Finset.univ.image (y i)).card ≤ Fintype.card (T i) := Finset.card_image_le
    dsimp only [S]
    rw [Finset.card_compl]
    specialize hk i
    specialize hd i
    specialize hn i
    specialize hD i
    omega
  obtain ⟨Z, hz, sub, card⟩ := eligible.takeSubset field.size (cap.sub deg) room
  refine ⟨fun i => (Z i)ᶜ, Z, ?_, hz, ?_, ?_, ?_, ?_⟩
  · refine TestTime.build _ field.size ?_
    intro J B _ w s a env ha
    simpa only [Finset.mem_compl] using ((hz.pull s env).apply ha).truthNot
  · intro i a
    exact Finset.mem_compl.mpr fun ha =>
      Finset.mem_compl.mp (sub i ha) (Finset.mem_image_of_mem (y i) (Finset.mem_univ a))
  · intro i
    exact Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h h'
  · intro i
    rw [card, Nat.sub_add_cancel (hd i)]
  · intro i
    rw [Finset.card_compl, card]
    specialize hk i
    omega

#print axioms FieldTime.retainedRows

end Andreev.Bit
