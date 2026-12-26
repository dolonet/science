import Grid.Movable
import Grid.Enumeration
/-! Failure certificates for Section 3 and the two-start equality of Section 4. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A B X T : Finset G}

theorem allowed_black (o : Anchor G) (h : Valid X A B T) (ha : A.Nonempty) (v : G) :
    shift A v ∈ table X A B T ↔ v ∈ T := by
  refine ⟨fun hv => ?_,h.black_mem⟩
  have he : Lower (table X A B T) (shift A v) :=
    ⟨hv,fun D hd => by rw [shift_card]; exact ((theorem1_weights h).2.2 D hd).1⟩
  obtain ⟨w,hw,ew⟩ := mem_image.mp ((theorem1_lower h).mp he)
  exact (o.free ha ew) ▸ hw

theorem failure_certificate (o : Anchor G) (h : Valid X A B T)
    (hf : ¬ Dictionary X (table X A B T)) :
    (A = ∅ ∧ ∅ ∈ table X A B T) ∨
    (A.Nonempty ∧ ∃ v ∈ T, ∃ u ∈ fits X A \ T,
      shift A v ∈ table X A B T ∧ shift A u ∉ table X A B T) := by
  obtain ⟨v,hv⟩ := h.active
  by_cases ha : A.Nonempty
  · have hs := h.allowed.trans (h.fitsBlack ha)
    have ht : ¬ fits X A ⊆ T := fun ht =>
      hf ((theorem4_simple o h).mpr ⟨ha,Subset.antisymm hs ht⟩)
    obtain ⟨u,hu,he⟩ := not_subset.mp ht
    exact Or.inr ⟨ha,v,hv,u,mem_sdiff.mpr ⟨hu,he⟩,h.black_mem hv,
      fun h₁ => he ((allowed_black o h ha u).mp h₁)⟩
  · have he := not_nonempty_iff_eq_empty.mp ha
    exact Or.inl ⟨he,by simpa [he] using h.black_mem hv⟩

theorem first_missing {U : Finset G} (hp : U.card = T.card + 1) (hs : U ⊆ fits X A) :
    ∃ u ∈ U, u ∈ fits X A \ T := by
  have ht : ¬ U ⊆ T := fun ht => by have := card_le_card ht; omega
  obtain ⟨u,hu,he⟩ := not_subset.mp ht
  exact ⟨u,hu,mem_sdiff.mpr ⟨hs hu,he⟩⟩

theorem cardinal_test {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    {A B T : Finset (ι → ℤ)} (h : Valid (screen n) A B T) (hl : low (A ∪ B) = 0) :
    Dictionary (screen n) (table (screen n) A B T) ↔
      A.Nonempty ∧ T.card = places n (sides (A ∪ B)) ∧ hull A = hull (A ∪ B) := by
  obtain ⟨v,hv⟩ := h.active
  have he := shape_fits (n:=n) (D:=A ∪ B) (mem_shapes.mpr ⟨h.mask,hl,v,h.allowed hv⟩)
  have hc : (fits (screen n) (A ∪ B)).card = places n (sides (A ∪ B)) :=
    by rw [he,screen_card]; rfl
  rw [theorem4_rectangle h,← hc]
  exact and_congr_right fun _ => and_congr
    ⟨fun e => congrArg card e,fun e => eq_of_subset_of_card_le h.allowed e.ge⟩ Iff.rfl

theorem two_start_equality {o : Anchor G} (ha : A ∈ shapes o X) (hl : (fits X A).card = 2) :
    (whites X A (fits X A)).card + (fits X A).card * 2^(X.card - A.card) =
      (groupOf X A).card := by
  let J := (fits X A).image (fun v => ({v} : Finset G))
  have sub : insert (fits X A) J ⊆ subsets (fits X A) := by
    intro S hs
    rcases mem_insert.mp hs with e | h
    · rw [e]; exact full_choice ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
  have hn : fits X A ∉ J := by
    intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    rw [← eq,card_singleton] at hl
    omega
  have counts : ∀ v ∈ fits X A, (whites X A {v}).card = 2^(X.card-A.card) := by
    intro v hv
    have hh := mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
    rw [card_whites ha hh,fits_one,shift_card]
  have e : (∑ S ∈ J, (whites X A S).card) = (fits X A).card * 2^(X.card-A.card) := by
    dsimp only [J]
    rw [sum_image (by intro x _ y _ he; simpa using he)]
    rw [sum_congr rfl counts,sum_const,smul_eq_mul]
  unfold groupOf
  rw [card_biUnion (fun _ ht _ hs hne => disj_whites ha ha ht hs (Or.inr hne)),← e,← sum_insert (f := fun S => (whites X A S).card) hn]
  have he : insert (fits X A) J = subsets (fits X A) := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_subsets,card_insert_of_not_mem hn]
    have hj : J.card = (fits X A).card := card_image_of_injective _ (fun x y eq => by simpa using eq)
    rw [hj,hl]
    decide
  rw [he]

end Grid
