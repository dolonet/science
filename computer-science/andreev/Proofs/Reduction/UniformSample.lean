import HittingRows
import SampleSize

namespace Andreev.Network

/-- All tests whose good sets contain this sample succeed at a density of at
least two thirds. Repetition of the same sampled row costs only one address. -/
theorem uniform_sample {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
    (good : I → K → Prop) (n : ℕ) (bound : Fintype.card I ≤ Fintype.card K ^ (n + 1)) :
    ∃ S : Finset K, S.card ≤ sampleSize n (Fintype.card K) ∧
      ∀ i, (∀ a ∈ S, good i a) →
        ∃ R : Finset K, 2 * Fintype.card K ≤ 3 * R.card ∧ ∀ a ∈ R, good i a := by
  classical
  let allowed (i : I) := Finset.univ.filter (good i)
  let Bad := {i : I // 3 * (allowed i).card < 2 * Fintype.card K}
  have count : Fintype.card Bad ≤ Fintype.card K ^ (n + 1) :=
    (Fintype.card_le_of_injective (fun i : Bad => i.val) Subtype.val_injective).trans bound
  obtain ⟨sample, hit⟩ := exists_hitting (fun i : Bad => allowed i.val)
    (fun i => i.property.le)
    ((Nat.mul_le_mul_right _ count).trans_lt (sampleSize_few n (Fintype.card K)))
  refine ⟨Finset.univ.image sample, ?_, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := sample))
  · intro i hi
    refine ⟨allowed i, ?_, fun _ ha => (Finset.mem_filter.mp ha).2⟩
    by_contra! h
    obtain ⟨j,hj⟩ := hit ⟨i,h⟩
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hi (sample j) (Finset.mem_image_of_mem sample (Finset.mem_univ j))⟩)

#print axioms uniform_sample

end Andreev.Network
