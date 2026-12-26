import Grid.UniformLimitsInvariant
import Grid.LossWindowFailures

/-! All but one invariant white table belong to both restricted samples.
The cube has asymptotically one invariant white table per subset of cells. -/
namespace Grid.Estimates
open Finset
variable {d : ℕ}

private def emptyOnly (d : ℕ) : Finset (Finset (Fin d → ℤ)) := {∅}

private theorem empty_only_table (X : Finset (Fin d → ℤ)) :
    table X ∅ X {0} = emptyOnly d := by
  ext E
  rw [mem_table,emptyOnly,mem_singleton]
  constructor
  · rintro ⟨hE,v,hv,_,hw⟩
    rw [mem_singleton.mp hv,shift_zero] at hw
    exact disjoint_self.mp (Disjoint.mono_left hE hw)
  · rintro rfl
    exact ⟨empty_subset _,0,mem_singleton_self _,by simp [Matches,shift_zero]⟩

private theorem empty_only_single (X : Finset (Fin d → ℤ)) (hx : X.Nonempty) :
    emptyOnly d ∈ byStart X ((axes (Fin d)).norm {0}) := by
  refine (mem_single_start (axes (Fin d)) hx).mpr ⟨∅,X,?_,(empty_only_table X).symm⟩
  refine ⟨by simp,by simpa using hx,by simp,?_⟩
  intro v hv
  simp [mem_singleton.mp hv, shift_zero]

private theorem empty_only_white (X : Finset (Fin d → ℤ)) (hx : X.Nonempty) :
    emptyOnly d ∈ White.invariantWhiteTables X := by
  classical
  have hh := empty_only_single X hx
  have hs := single_shift_shape (axes (Fin d)) hx
  rw [White.invariantWhiteTables,mem_filter,start_union (axes (Fin d))]
  refine ⟨mem_biUnion.mpr ⟨_,hs,hh⟩,by simp [emptyOnly],?_⟩
  intro E hE z _
  rw [emptyOnly,mem_singleton] at hE
  simp [hE,emptyOnly,shift]

theorem white_sample_common (X : Finset (Fin d → ℤ)) (hx : 1 < X.card) :
    sample X ∩ White.invariantWhiteTables X = (White.invariantWhiteTables X).erase (emptyOnly d) ∧
      multipleSample X ∩ White.invariantWhiteTables X = (White.invariantWhiteTables X).erase (emptyOnly d) := by
  let o := axes (Fin d)
  letI := Isolation.lexOrder d
  classical
  have hpos : X.Nonempty := card_pos.mp (by omega)
  have he0 : emptyOnly d ∉ sample X := by
    have hu : emptyOnly d ∈ searches X \ (sample X ∪ good X) := by
      rw [one_failure o hx]
      exact mem_singleton_self _
    exact fun h => (mem_sdiff.mp hu).2 (mem_union.mpr (Or.inl h))
  have hs : sample X ∩ White.invariantWhiteTables X = (White.invariantWhiteTables X).erase (emptyOnly d) := by
    ext f
    rw [mem_inter,mem_erase]
    constructor
    · exact fun ⟨h₁,h₂⟩ => ⟨fun he => he0 (he ▸ h₁),h₂⟩
    rintro ⟨hne,hW⟩
    obtain ⟨hf,he,_⟩ := mem_filter.mp hW
    refine ⟨?_,hW⟩
    by_contra hm
    have hg : f ∉ good X := by
      rintro hg
      obtain ⟨⟨A,B,T,_,rfl⟩,hd⟩ := mem_good.mp hg
      exact (dictionary_table.mp hd).1 he
    have hz : f ∈ searches X \ (sample X ∪ good X) :=
      mem_sdiff.mpr ⟨hf,fun h => (mem_union.mp h).elim hm hg⟩
    rw [one_failure o hx] at hz
    exact hne (mem_singleton.mp hz)
  refine ⟨hs,?_⟩
  ext f
  rw [mem_inter,mem_erase]
  constructor
  · exact fun ⟨h₁,h₂⟩ => ⟨fun he => he0 ((multiple_sub o hx).1 (he ▸ h₁)),h₂⟩
  rintro ⟨hne,hw⟩
  obtain ⟨hf,he,hi⟩ := mem_filter.mp hw
  refine ⟨?_,hw⟩
  rw [multiple_eq o hpos]
  refine mem_sdiff.mpr ⟨hf,fun h₀ => hne ?_⟩
  have hT := single_shift_shape o hpos
  have hg : f ∈ White.gap X (o.norm {0}) := mem_filter.mpr ⟨h₀,he,hi⟩
  have hE : emptyOnly d ∈ White.gap X (o.norm {0}) := by
    have hw := empty_only_white X hpos
    exact mem_filter.mpr ⟨empty_only_single X hpos,(mem_filter.mp hw).2⟩
  exact card_le_one.mp (White.gap_le_one hT) f hg (emptyOnly d) hE

theorem white_sample_counts (X : Finset (Fin d → ℤ)) (hx : 1 < X.card) :
    (sample X ∩ White.invariantWhiteTables X).card = (White.invariantWhiteTables X).card - 1 ∧
      (multipleSample X ∩ White.invariantWhiteTables X).card = (White.invariantWhiteTables X).card - 1 := by
  obtain ⟨h₁,h₂⟩ := white_sample_common X hx
  have he := empty_only_white X (card_pos.mp (by omega))
  rw [h₁,h₂,card_erase_of_mem he]
  exact ⟨rfl,rfl⟩

private theorem product_mask_self (n : Fin d → ℤ) : White.productMask n n = {0} := by
  ext v
  rw [White.mem_productMask,mem_singleton]
  constructor
  · intro h
    funext j
    have ⟨h₁,h₂,_⟩ := h j
    simp only [Pi.zero_apply]
    omega
  · intro h
    subst v
    simp

private theorem one_cell_face_valid {n : Fin d → ℤ} {T : Finset (Fin d → ℤ)}
    (hn : ∀ i, 1 ≤ n i) (hT : White.FaceCover n T) :
    Valid (screen n) ∅ {0} T ∧ White.Stable (screen n) {0} T := by
  have hp : White.ProductStarts n n T :=
    ⟨hn,fun _ => dvd_refl _,hT.1,hT.2.1,fun i _ => hT.2.2 i,
      fun v hv w _ e => (show w=v by funext i; exact e i rfl).symm ▸ hv⟩
  have hv := White.product_valid hn hp
  have hs := White.product_stable hp
  rw [product_mask_self] at hv hs
  exact ⟨hv,hs⟩

theorem white_count_face_lower (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    H 2 n ≤ (White.invariantWhiteTables (screen n)).card := by
  classical
  let S := White.faceCovers n
  let f := fun T => table (screen n) ∅ ({0} : Finset (Fin d → ℤ)) T
  have hv {T} (hT : T ∈ S) := one_cell_face_valid hn (White.mem_faceCovers.mp hT)
  have hi : Set.InjOn f ↑S := by
    intro T hT U hU eq
    obtain ⟨z,_,he,hT⟩ := table_alignment (axes (Fin d)) (hv hT).1 (hv hU).1 eq
    have hz : z = 0 := by simpa [shift,eq_comm] using he
    subst z
    rwa [shift_zero] at hT
  have hs : S.image f ⊆ White.invariantWhiteTables (screen n) := by
    intro F hF
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hF
    obtain ⟨hV,hI⟩ := hv ht
    have h₀ : low ({0} : Finset (Fin d → ℤ)) = 0 := by ext i; simp [low]
    exact White.mem_invariantWhiteTables.mpr ⟨{0},T,hV,h₀,hI,rfl⟩
  have hh := card_le_card hs
  rw [card_image_of_injOn hi,show S.card = H 2 n from White.card_faceCovers n] at hh
  exact hh

end Grid.Estimates
