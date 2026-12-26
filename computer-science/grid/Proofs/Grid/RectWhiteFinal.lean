import Grid.RectWhiteFibers
import Grid.WhiteProduct

namespace Grid.White
open Finset
variable {d : ℕ} {n p : Fin d → ℤ} {B T : Finset (Fin d → ℤ)}

theorem product_starts_of_stable (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) : ProductStarts n (n - high B) T := by
  refine ⟨?_,white_period_dvd h hnorm hi,h.active,normalized_white_positions h hnorm,?_,?_⟩
  · intro i
    obtain ⟨v, hv⟩ := h.active
    exact (mem_screen.mp (normalized_white_positions h hnorm hv) i).1.trans
      (mem_screen.mp (normalized_white_positions h hnorm hv) i).2
  · intro i he
    simp only [Pi.sub_apply] at he
    simpa only [he] using white_faces h hnorm hi i
  · intro v hv w hw he
    exact white_saturation h hnorm hi hv hw he

/-- Theorem 7 with the allowed starts expressed by face conditions and full fibres. -/
theorem theorem7_fibres (hn : ∀ i, 1 ≤ n i)
    (h : Valid (screen n) ∅ B T) (hnorm : low B = 0) :
    Stable (screen n) B T ↔ ∃ p, ProductStarts n p T ∧ B = productMask n p := by
  constructor
  · intro hi
    have starts := product_starts_of_stable h hnorm hi
    exact ⟨_, starts, mask_of_starts hn starts h hi⟩
  · rintro ⟨p, hp, rfl⟩
    exact product_stable hp

def selectedLengths (n : Fin d → ℤ) (J : Fin d → Prop) (i : Subtype J) : ℤ := n i

def selectedProject (J : Fin d → Prop) (v : Fin d → ℤ) (i : Subtype J) : ℤ := v i

def selectedLift (p : Fin d → ℤ) (J : Fin d → Prop) [DecidablePred J] [Fintype (Subtype J)]
    (S : Finset (Subtype J → ℤ)) : Finset (Fin d → ℤ) :=
  (screen p).filter (fun v => selectedProject J v ∈ S)

abbrev FlatAxes (n p : Fin d → ℤ) := {i : Fin d // p i = n i}

abbrev flatLengths (n p : Fin d → ℤ) := selectedLengths n (fun i => p i = n i)

abbrev flatProject (n p : Fin d → ℤ) := selectedProject (fun i => p i = n i)

abbrev flatLift (n p : Fin d → ℤ) := selectedLift p (fun i => p i = n i)

def FaceCover {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℤ)
    (S : Finset (ι → ℤ)) : Prop :=
  S.Nonempty ∧ S ⊆ screen m ∧
  ∀ i, (∃ s ∈ S, s i = 1) ∧ (∃ s ∈ S, s i = m i)

theorem selected_lift_witness {J : Fin d → Prop} [DecidablePred J] [Fintype (Subtype J)]
    {S : Finset (Subtype J → ℤ)} (hJ : ∀ i, J i ↔ p i = n i)
    (hp : ∀ i, 1 ≤ p i) (hS : S ⊆ screen (selectedLengths n J))
    (s : Subtype J → ℤ) (hs : s ∈ S) :
    ∃ v ∈ selectedLift p J S, selectedProject J v = s := by
  let v := fun i => if hi : J i then s ⟨i, hi⟩ else 1
  have hv : selectedProject J v = s := by
    funext i
    simp [selectedProject, v, i.2]
  refine ⟨v, mem_filter.mpr ⟨mem_screen.mpr ?_, hv.symm ▸ hs⟩, hv⟩
  intro i
  by_cases hi : J i
  · have bounds := mem_screen.mp (hS hs) ⟨i, hi⟩
    simpa [v, hi, selectedLengths, (hJ i).mp hi] using bounds
  · simpa [v, hi] using hp i

theorem selected_lift_image {J : Fin d → Prop} [DecidablePred J] [Fintype (Subtype J)]
    {S : Finset (Subtype J → ℤ)} (hJ : ∀ i, J i ↔ p i = n i)
    (hp : ∀ i, 1 ≤ p i) (hS : S ⊆ screen (selectedLengths n J)) :
    (selectedLift p J S).image (selectedProject J) = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hv).2
  · intro hs
    exact mem_image.mpr (selected_lift_witness hJ hp hS s hs)

theorem product_starts_iff_selected (J : Fin d → Prop) [DecidablePred J] [Fintype (Subtype J)]
    (hJ : ∀ i, J i ↔ p i = n i) :
    ProductStarts n p T ↔ (∀ i, 1 ≤ p i) ∧ (∀ i, p i ∣ n i) ∧
      ∃ S, FaceCover (selectedLengths n J) S ∧ T = selectedLift p J S := by
  classical
  constructor
  · intro h
    let S := T.image (selectedProject J)
    have hS : FaceCover (selectedLengths n J) S := by
      refine ⟨h.active.image _, ?_, ?_⟩
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        apply mem_screen.mpr
        intro i
        have bounds := mem_screen.mp (h.bounded hv) i.1
        simpa [selectedProject, selectedLengths, (hJ i).mp i.2] using bounds
      · intro i
        obtain ⟨⟨a, ha, ha1⟩, ⟨b, hb, hbN⟩⟩ := h.faces i.1 ((hJ i).mp i.2)
        exact ⟨⟨selectedProject J a, mem_image_of_mem _ ha, ha1⟩,
          ⟨selectedProject J b, mem_image_of_mem _ hb, hbN⟩⟩
    refine ⟨h.positive, h.divides, S, hS, ?_⟩
    ext v
    rw [selectedLift, mem_filter]
    constructor
    · intro hv
      exact ⟨h.bounded hv, mem_image_of_mem _ hv⟩
    · rintro ⟨hv, hvS⟩
      obtain ⟨w, hw, he⟩ := mem_image.mp hvS
      exact h.fibres w hw v hv (fun i hi => (congrFun he ⟨i, (hJ i).mpr hi⟩).symm)
  · rintro ⟨hp, hd, S, hS, rfl⟩
    have lift := fun s hs => selected_lift_witness hJ hp hS.2.1 s hs
    refine ⟨hp, hd, ?_, filter_subset _ _, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hS.1
      obtain ⟨v, hv, _⟩ := lift s hs
      exact ⟨v, hv⟩
    · intro i hi
      obtain ⟨⟨a, ha, ha1⟩, ⟨b, hb, hbN⟩⟩ := hS.2.2 ⟨i, (hJ i).mpr hi⟩
      obtain ⟨v, hv, hve⟩ := lift a ha
      obtain ⟨w, hw, hwe⟩ := lift b hb
      exact ⟨⟨v, hv, (congrFun hve ⟨i, (hJ i).mpr hi⟩).trans ha1⟩,
        ⟨w, hw, (congrFun hwe ⟨i, (hJ i).mpr hi⟩).trans hbN⟩⟩
    · intro v hv w hw he
      have same : selectedProject J w = selectedProject J v := funext fun i => he i.1 ((hJ i).mp i.2)
      exact mem_filter.mpr ⟨hw, same.symm ▸ (mem_filter.mp hv).2⟩

theorem product_starts_iff_flat :
    ProductStarts n p T ↔ (∀ i, 1 ≤ p i) ∧ (∀ i, p i ∣ n i) ∧
      ∃ S, FaceCover (flatLengths n p) S ∧ T = flatLift n p S :=
  product_starts_iff_selected _ (fun _ => Iff.rfl)

/-- Theorem 7 with the flat-axis set of positions written as an explicit projection. -/
theorem theorem7 (hn : ∀ i, 1 ≤ n i)
    (h : Valid (screen n) ∅ B T) (hnorm : low B = 0) :
    Stable (screen n) B T ↔ ∃ p, (∀ i, 1 ≤ p i) ∧ (∀ i, p i ∣ n i) ∧
      ∃ S, FaceCover (flatLengths n p) S ∧ T = flatLift n p S ∧ B = productMask n p := by
  rw [theorem7_fibres hn h hnorm]
  constructor
  · rintro ⟨p, hp, hB⟩
    obtain ⟨hp1, hd, S, hS, hT⟩ := product_starts_iff_flat.mp hp
    exact ⟨p, hp1, hd, S, hS, hT, hB⟩
  · rintro ⟨p, hp1, hd, S, hS, hT, hB⟩
    exact ⟨p, product_starts_iff_flat.mpr ⟨hp1, hd, S, hS, hT⟩, hB⟩

end Grid.White
