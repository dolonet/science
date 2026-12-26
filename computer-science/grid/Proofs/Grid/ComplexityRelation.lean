import Grid.ComplexityRow

/-! # Section 7. A relation between a row pattern and two finite supports -/
namespace Grid.Complexity.Row
open Finset
variable {n : ℕ} {u : Point} {A B T : Finset Point}
variable {p : ℕ → Option Bool} {mode : Mode} {r : Rule n mode}

structure Colours (p : ℕ → Option Bool) (A B : Finset Point) : Prop where
  black : ∀ u, u ∈ A ↔ ∃ j, p j = some true ∧ off j = u
  white : ∀ u, u ∈ B ↔ ∃ j, p j = some false ∧ off j = u

theorem Colours.mask (h : Colours p A B) (u : Point) :
    u ∈ A ∪ B ↔ ∃ j, p j ≠ none ∧ off j = u := by
  rw [mem_union,h.black,h.white]
  constructor
  · rintro (⟨j,hj,e⟩|⟨j,hj,e⟩) <;> exact ⟨j,by simp [hj],e⟩
  · rintro ⟨j,hj,rfl⟩
    cases he : p j with
    | none => exact (hj he).elim
    | some b =>
      cases b
      · exact Or.inr ⟨j,he,rfl⟩
      · exact Or.inl ⟨j,he,rfl⟩

theorem Colours.mask_off (h : Colours p A B) (j : ℕ) :
    off j ∈ A ∪ B ↔ p j ≠ none := by
  rw [h.mask]
  exact ⟨fun ⟨_,hj,e⟩ => off_inj e ▸ hj,fun hj => ⟨j,hj,rfl⟩⟩

theorem Colours.sep (h : Colours p A B) : Disjoint A B := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨j,hj,rfl⟩ := (h.black _).mp hu
  obtain ⟨i,hi,e⟩ := (h.white _).mp hv
  rw [off_inj e,hj] at hi
  contradiction

theorem Colours.inside (h : Colours p A B) (s n : ℕ) :
    Fits n p s ↔ shift (A ∪ B) (idx s) ⊆ cells n := by
  constructor
  · intro hs u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := (h.mask _).mp hv
    rw [off_idx,idx_mem]
    exact hs _ hj
  · intro hs j hj
    have hh := hs (shifted ((h.mask_off _).mpr hj) (idx s))
    rwa [off_idx,idx_mem] at hh

theorem Colours.origin (h : Colours p A B) (hp : p 0 ≠ none) :
    (axes Unit).loc (A ∪ B) = 0 := by
  have hz : off 0 ∈ A ∪ B := (h.mask_off _).mpr hp
  obtain ⟨⟨x,hx,e⟩,hl⟩ := low_spec ⟨_,hz⟩ ()
  obtain ⟨j,_,rfl⟩ := (h.mask _).mp hx
  apply point_eq
  change low (A ∪ B) () = 0
  exact le_antisymm (hl _ hz) (by rw [← e]; exact Int.ofNat_nonneg _)

theorem Colours.dense (h : Colours p A B) :
    (∀ i j : ℕ, i ≤ j → off j ∈ A ∪ B → off i ∈ A ∪ B) ↔ Dense p := by
  simp only [h.mask_off,Dense]

theorem colours_box {M : Finset Point} (hm : M.Nonempty) (hl : (axes Unit).loc M = 0) :
    (∀ i j : ℕ, i ≤ j → off j ∈ M → off i ∈ M) ↔ M = box (sides M) := by
  constructor
  · intro hd
    apply Subset.antisymm
    · have h := subset_hull hm
      change low M = 0 at hl
      rw [hull,hl] at h
      simpa [box,sides] using h
    · intro u hu
      obtain ⟨⟨v,hv,he⟩,_⟩ := high_spec hm ()
      have hp := mem_rect.mp hu ()
      simp only [sides,Pi.zero_apply, Pi.add_apply, Pi.one_apply,Pi.sub_apply] at hp
      have hv0 := (low_spec hm ()).2 v hv
      change low M = 0 at hl
      rw [hl] at hv0
      change 0 ≤ v () at hv0
      have hj := off_exists hv0
      have hi := off_exists hp.1
      have hij : (u ()).toNat ≤ (v ()).toNat := Int.toNat_le_toNat (by omega)
      exact hi ▸ hd _ _ hij (hj.symm ▸ hv)
  · intro hb i j hij hj
    rw [hb] at hj ⊢
    apply mem_rect.mpr
    intro k
    have h := mem_rect.mp hj k
    simp only [off,Pi.zero_apply] at h ⊢
    omega

structure Related (r : Rule n mode) (A B T : Finset Point) : Prop where
  colours : Colours r.pattern A B
  starts : ∀ u, u ∈ T ↔ ∃ s, r.starts s ∧ idx s = u

theorem Related.active (hr : Related r A B T) (s : ℕ) :
    idx s ∈ T ↔ r.starts s := by
  rw [hr.starts]
  exact ⟨fun ⟨_,hs,e⟩ => idx_inj e ▸ hs,fun hs => ⟨s,hs,rfl⟩⟩

theorem Related.valid (h : Related r A B T) : Valid (cells n) A B T := by
  obtain ⟨s,hs⟩ := r.hasStart
  refine ⟨h.colours.sep,⟨_,(h.colours.mask_off _).mpr r.first⟩,⟨_,(h.active _).mpr hs⟩,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := (h.starts _).mp hu
  exact (h.colours.inside _ _).mp (r.valid _ hv)

theorem Related.placement (h : Related r A B T) {s : ℕ} (hs : r.starts s) (x : Image n) :
    Holds (r.term s) x ↔ Matches A B (idx s) (support x) := by
  constructor
  · intro hc
    constructor
    · intro u hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := (h.colours.black _).mp ha
      have hjn := r.valid _ hs j (by simp [hj])
      have hh := hc ⟨s+j,hjn⟩ true (by rwa [r.cell])
      rw [off_idx]
      exact (index_support _ ⟨s+j,hjn⟩).mpr hh
    · apply disjoint_left.mpr
      intro u hu hm
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := (h.colours.white _).mp hb
      have hjn := r.valid _ hs j (by simp [hj])
      have hh := hc ⟨s+j,hjn⟩ false (by rwa [r.cell])
      rw [off_idx] at hm
      exact Bool.false_ne_true (hh.symm.trans ((index_support _ ⟨s+j,hjn⟩).mp hm))
  · rintro ⟨ha,hb⟩ i c hi
    have hle : s ≤ i.val := by
      by_contra hn
      simp [Rule.term,hn] at hi
    rw [Rule.term,if_pos hle] at hi
    have hid : off (i.val-s) + idx s = idx i.val := by
      rw [off_idx,Nat.add_sub_of_le hle]
    cases c with
    | true =>
      apply (index_support _ _).mp
      exact ha (mem_image.mpr ⟨_,(h.colours.black _).mpr ⟨_,hi,rfl⟩,hid⟩)
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hh
      exact disjoint_left.mp hb (mem_image.mpr ⟨_,(h.colours.white _).mpr ⟨_,hi,rfl⟩,hid⟩)
        ((index_support x i).mpr hh)

theorem Related.accepts (h : Related r A B T) (x : Image n) :
    r.accepts x ↔ support x ∈ Grid.table (cells n) A B T := by
  rw [mem_table,and_iff_right (support_sub x)]
  constructor
  · rintro ⟨s,hs,hh⟩
    exact ⟨_,(h.active s).mpr hs,(h.placement hs x).mp hh⟩
  · rintro ⟨u,hu,hh⟩
    obtain ⟨s,hs,rfl⟩ := (h.starts _).mp hu
    exact ⟨s,hs,(h.placement hs x).mpr hh⟩

end Grid.Complexity.Row

