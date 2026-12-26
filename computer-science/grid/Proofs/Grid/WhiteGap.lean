import Grid.WhiteLemma
import Grid.WhiteSingleton
import Grid.Dual

/-! A sharp bound within one translation class of start sets. -/
namespace Grid.White
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X T : Finset G} {o : Anchor G} {f : Finset (Finset G)}

/-- Invariant truth tables that accept the empty image. -/
noncomputable def gap (X T : Finset G) := by
  classical
  exact (byStart X T).filter (fun f =>
    ∅ ∈ f ∧ ∀ E ∈ f, ∀ z, shift E z ⊆ X → shift E z ∈ f)

theorem mem_gap (ht : T ∈ shapes o X) :
    f ∈ gap X T ↔ ∃ B, Valid X ∅ B T ∧ Stable X B T ∧ f = table X ∅ B T := by
  classical
  rw [gap, mem_filter, mem_start ht]
  constructor
  · rintro ⟨⟨A,B,h,rfl⟩,he,hi⟩
    obtain ⟨v, _, ha, _⟩ := (mem_table.mp he).2
    have e : A = ∅ := by
      have hh := Finset.card_le_card ha
      simpa using hh
    subst A
    exact ⟨B,h,hi,rfl⟩
  · rintro ⟨B,h,hi,rfl⟩
    obtain ⟨v,hv⟩ := h.active
    exact ⟨⟨_,_,h,rfl⟩,by simpa using h.black_mem hv,hi⟩

theorem gap_le_one (ht : T ∈ shapes o X) : (gap X T).card ≤ 1 := by
  apply card_le_one.mpr
  intro f hf g hg
  obtain ⟨B,h,hi,rfl⟩ := (mem_gap ht).mp hf
  obtain ⟨C,k,ki,rfl⟩ := (mem_gap ht).mp hg
  rw [(lemma6 h hi).2 C k ki]

theorem half (ht : T ∈ shapes o X) :
    2 * (gap X T).card ≤ (byStart X T).card ∧
    (2 * (gap X T).card = (byStart X T).card ↔ (fits X T).card = 1) := by
  have h := gap_le_one ht
  have hp := card_pos.mpr (mem_shapes.mp ht).2.2
  rw [card_byStart ht]
  by_cases he : (fits X T).card = 1
  · obtain ⟨B,hb,hi⟩ := single (mem_shapes.mp ht).1 he
    have hn : 0 < (gap X T).card := card_pos.mpr
      ⟨_,(mem_gap ht).mpr ⟨B,hb,hi,rfl⟩⟩
    rw [he]
    omega
  · have hl : 3^2 ≤ (3:ℕ)^(fits X T).card :=
      pow_le_pow_right (by decide) (by omega)
    omega

end Grid.White
