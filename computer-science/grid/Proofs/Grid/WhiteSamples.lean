import Grid.WhiteGap
import Grid.WhiteOverlap

/-! Conditional gap in cardinality form. Shapes are used to index disjoint
sets of truth tables. The predicate on cardinalities can select any collection
of sizes with a specified positive minimum. -/
namespace Grid.White
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X : Finset G} {o : Anchor G} {U : Finset (Finset G)}

theorem family (hU : U ⊆ shapes o X) :
    2 * (U.biUnion (gap X)).card ≤ (U.biUnion (byStart X)).card ∧
    (2 * (U.biUnion (gap X)).card = (U.biUnion (byStart X)).card ↔
      ∀ T ∈ U, (fits X T).card = 1) := by
  have sub (T : Finset G) : gap X T ⊆ byStart X T := by
    classical
    exact filter_subset _ _
  have dis : ∀ T ∈ U, ∀ S ∈ U, T ≠ S → Disjoint (byStart X T) (byStart X S) :=
    fun _ ht _ hs => start_disjoint (hU ht) (hU hs)
  have small : ∀ T ∈ U, ∀ S ∈ U, T ≠ S → Disjoint (gap X T) (gap X S) :=
    fun T ht S hs ne => Disjoint.mono (sub T) (sub S) (dis T ht S hs ne)
  have le : ∀ T ∈ U, 2 * (gap X T).card ≤ (byStart X T).card :=
    fun _ ht => (half (hU ht)).1
  rw [card_biUnion small, card_biUnion dis, mul_sum, sum_eq_sum_iff_of_le le]
  exact ⟨sum_le_sum le, ⟨fun h T ht => (half (hU ht)).2.mp (h T ht),
    fun h T ht => (half (hU ht)).2.mpr (h T ht)⟩⟩

theorem samples (o : Anchor G) (X : Finset G) (w : ℕ) (hw : 0 < w) (hn : w ≤ X.card)
    (keep : ℕ → Prop) [DecidablePred keep] (yes : keep w) (lo : ∀ k, keep k → w ≤ k) :
    let U := (shapes o X).filter (fun T => keep T.card)
    0 < (U.biUnion (byStart X)).card ∧
    2 * (U.biUnion (gap X)).card ≤ (U.biUnion (byStart X)).card ∧
    (2 * (U.biUnion (gap X)).card = (U.biUnion (byStart X)).card ↔
      ∀ z : G, z ≠ 0 → (X ∩ shift X z).card < w) := by
  intro U
  have sub : U ⊆ shapes o X := filter_subset _ _
  obtain ⟨le,eq⟩ := family sub
  refine ⟨?_,le,eq.trans ⟨?_,?_⟩⟩
  · obtain ⟨S,hS,hc⟩ := le_card_iff_exists_subset_card.mp hn
    have hs : o.norm S ∈ shapes o X :=
      mem_image.mpr ⟨S,mem_subsets.mpr ⟨card_pos.mp (hc ▸ hw),hS⟩,rfl⟩
    have hu : o.norm S ∈ U := mem_filter.mpr ⟨hs,by simpa [Anchor.norm,hc] using yes⟩
    have hp := card_pos.mpr (mem_shapes.mp hs).2.2
    have hq : 3^1 ≤ (3:ℕ)^(fits X (o.norm S)).card :=
      pow_le_pow_right (by decide) hp
    have hpos : 0 < (byStart X (o.norm S)).card := by rw [card_byStart hs]; omega
    obtain ⟨f,hf⟩ := card_pos.mp hpos
    exact card_pos.mpr ⟨f,mem_biUnion.mpr ⟨_,hu,hf⟩⟩
  · intro h
    apply (threshold o w hw).mp
    intro T ht hc
    exact h T (mem_filter.mpr ⟨ht,hc.symm ▸ yes⟩)
  · intro h T ht
    obtain ⟨hs,hk⟩ := mem_filter.mp ht
    have he := lo _ hk
    exact (threshold o T.card (hw.trans_le he)).mpr
      (fun z hz => (h z hz).trans_le he) T hs rfl

end Grid.White
