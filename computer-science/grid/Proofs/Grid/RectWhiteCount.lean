import Grid.RectWhiteFinal
import Grid.Enumeration

namespace Grid.White
open Finset
variable {d : ℕ} {n : Fin d → ℤ}

/-- All distinct invariant search tables accepting the empty support. -/
noncomputable def invariantWhiteTables {G : Type} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) : Finset (Finset (Finset G)) := by
  classical
  exact (searches X).filter (fun f =>
    ∅ ∈ f ∧ ∀ E ∈ f, ∀ z, shift E z ⊆ X → shift E z ∈ f)

theorem mem_invariantWhiteTables {f : Finset (Finset (Fin d → ℤ))} :
    f ∈ invariantWhiteTables (screen n) ↔
      ∃ B T, Valid (screen n) ∅ B T ∧ low B = 0 ∧ Stable (screen n) B T ∧
        f = table (screen n) ∅ B T := by
  classical
  rw [invariantWhiteTables, mem_filter, mem_searches]
  constructor
  · rintro ⟨hs, he, hi⟩
    obtain ⟨A, B, T, hv, rfl, hnorm⟩ := normals (axes (Fin d)) hs
    obtain ⟨_, v, _, ha, _⟩ := mem_table.mp he
    have hA : A = ∅ := by
      have hh := card_le_card ha
      simpa using hh
    subst A
    exact ⟨B, T, hv, by simpa using hnorm, hi, rfl⟩
  · rintro ⟨B, T, hv, _, hi, rfl⟩
    obtain ⟨v, hvT⟩ := hv.active
    exact ⟨⟨∅, B, T, hv, rfl⟩, by simpa using hv.black_mem hvT, hi⟩

/-- Positive proper divisors, written with the same integer coordinates as the screen. -/
def properDivisors (m : ℤ) := (interval 1 (m - 1)).filter (· ∣ m)

/-- The number of positive divisors of an integer side length. -/
def divisorCount (m : ℤ) := ((interval 1 m).filter (· ∣ m)).card

theorem mem_properDivisors {m q : ℤ} :
    q ∈ properDivisors m ↔ 1 ≤ q ∧ q < m ∧ q ∣ m := by
  simp only [properDivisors, mem_filter, mem_interval]
  constructor
  · rintro ⟨⟨hl, hu⟩, hd⟩
    exact ⟨hl, by omega, hd⟩
  · rintro ⟨hl, hu, hd⟩
    exact ⟨⟨hl, by omega⟩, hd⟩

theorem card_properDivisors {m : ℤ} (hm : 1 ≤ m) :
    (properDivisors m).card = divisorCount m - 1 := by
  have he : (interval 1 m).filter (· ∣ m) = insert m (properDivisors m) := by
    ext x
    rw [mem_filter, mem_interval, mem_insert, mem_properDivisors]
    constructor
    · rintro ⟨⟨hl, hu⟩, hd⟩
      rcases lt_or_eq_of_le hu with hlt | hEq
      · exact Or.inr ⟨hl, hlt, hd⟩
      · exact Or.inl hEq
    · rintro (rfl | ⟨hl, hu, hd⟩)
      · exact ⟨⟨hm, le_rfl⟩, dvd_refl _⟩
      · exact ⟨⟨hl, hu.le⟩, hd⟩
  unfold divisorCount
  rw [he, card_insert_of_not_mem (by simp [mem_properDivisors])]
  omega

section FaceCount

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℤ}

/-- Nonempty subsets of a box meeting all first and last faces. -/
noncomputable def faceCovers (m : ι → ℤ) := by
  classical
  exact (screen m).powerset.filter (FaceCover m)

theorem mem_faceCovers {S : Finset (ι → ℤ)} : S ∈ faceCovers m ↔ FaceCover m S := by
  classical
  rw [faceCovers, mem_filter, mem_powerset]
  exact ⟨And.right, fun hs => ⟨hs.2.1, hs⟩⟩

private theorem face_iff_extrema {S : Finset (ι → ℤ)} :
    FaceCover m S ↔ S.Nonempty ∧ low S = 1 ∧ high S = m := by
  constructor
  · intro hs
    refine ⟨hs.1, ?_, ?_⟩
    · funext i
      obtain ⟨v, hv, he⟩ := (hs.2.2 i).1
      obtain ⟨u, hu, heu⟩ := (low_spec hs.1 i).1
      change low S i = 1
      have hvlo := (low_spec hs.1 i).2 v hv
      have hulo := (mem_screen.mp (hs.2.1 hu) i).1
      exact le_antisymm (he ▸ hvlo) (heu ▸ hulo)
    · funext i
      obtain ⟨v, hv, he⟩ := (hs.2.2 i).2
      obtain ⟨u, hu, heu⟩ := (high_spec hs.1 i).1
      exact le_antisymm (heu ▸ (mem_screen.mp (hs.2.1 hu) i).2)
        (he ▸ (high_spec hs.1 i).2 v hv)
  · rintro ⟨hne, hlo, hhi⟩
    refine ⟨hne, fun x hx => mem_screen.mpr fun i => ?_, fun i => ?_⟩
    · simpa only [hlo, hhi, Pi.one_apply] using
        And.intro ((low_spec hne i).2 x hx) ((high_spec hne i).2 x hx)
    · simpa only [hlo, hhi, Pi.one_apply] using
        And.intro (low_spec hne i).1 (high_spec hne i).1

private theorem high_shift {S : Finset (ι → ℤ)} (hS : S.Nonempty) (z : ι → ℤ) :
    high (shift S z) = high S + z := by
  funext i
  obtain ⟨⟨a, ha, ea⟩, la⟩ := high_spec hS i
  obtain ⟨⟨b, hb, eb⟩, lb⟩ := high_spec (nonempty_shift.mpr hS : (shift S z).Nonempty) i
  have l := la _ (mem_shift.mp hb)
  have r := lb _ (shifted ha z)
  simp only [Pi.sub_apply, Pi.add_apply] at l r ⊢
  omega

private theorem face_iff_shift_mask {S : Finset (ι → ℤ)} :
    S ∈ faceCovers m ↔ shift S (-1) ∈ masks m := by
  rw [mem_faceCovers, face_iff_extrema, masks_iff, nonempty_shift]
  apply and_congr_right
  intro hS
  have hlo : low (shift S (-1)) = low S + (-1) := (axes ι).move S hS _
  rw [hlo, sides, high_shift hS, add_assoc, neg_add_self, add_zero]
  simp only [← sub_eq_add_neg, sub_eq_zero]

theorem card_faceCovers (m : ι → ℤ) : (faceCovers m).card = H 2 m := by
  classical
  have he : (faceCovers m).image (fun S => shift S (-1)) = masks m := by
    ext D
    constructor
    · rintro h
      obtain ⟨S, hS, rfl⟩ := mem_image.mp h
      exact face_iff_shift_mask.mp hS
    · intro h
      have hh : shift (shift D 1) (-1) = D := by rw [shift_shift, add_neg_self, shift_zero]
      exact mem_image.mpr ⟨shift D 1, face_iff_shift_mask.mpr (hh.symm ▸ h), hh⟩
  have hh : H 2 m = (masks m).card := by simp [H]
  rw [hh, ← he, card_image_of_injective]
  intro S R h
  simpa [shift_shift] using congrArg (fun U => shift U 1) h

end FaceCount

end Grid.White
