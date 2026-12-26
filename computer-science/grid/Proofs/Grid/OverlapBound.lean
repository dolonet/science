import Grid.LossWindowDisplacements
import Grid.IsolationVectors

/-! A bound for popular differences by discarding the least points. -/
namespace Grid.OverlapBound
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G] {X : Finset G}

theorem pairs (X D : Finset G) (a : ℕ) (ha : ∀ z ∈ D, a ≤ overlap X z) :
    D.card*a ≤ X.card*X.card := by
  let f := fun t : G × G => t.1 - t.2
  have one (z : G) : overlap X z ≤ ((X ×ˢ X).filter (fun t => f t = z)).card := by
    let S := (X ×ˢ X).filter (fun t => f t = z)
    have h : X ∩ shift X z ⊆ S.image Prod.fst := by
      intro x hx
      obtain ⟨hl,hr⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨(x,x-z),mem_filter.mpr
        ⟨mem_product.mpr ⟨hl,mem_shift.mp hr⟩,sub_sub_cancel x z⟩,rfl⟩
    exact (card_le_card h).trans card_image_le
  calc
    _ = ∑ _ ∈ D, a := by simp
    _ ≤ ∑ z ∈ D, ((X ×ˢ X).filter (fun t => f t = z)).card :=
      sum_le_sum fun z hz => (ha z hz).trans (one z)
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter,← card_product]
      exact card_filter_le _ _

private theorem positive_erase (hn : X.Nonempty) (z : G) (hz : 0 ≤ z) :
    overlap X z ≤ overlap (X.erase (X.min' hn)) z + 1 := by
  let x := X.min' hn
  let Y := X.erase x
  have h : (X ∩ shift X z) ⊆ insert (x+z) (Y ∩ shift Y z) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_inter.mp ha
    have hu := mem_shift.mp hy
    by_cases he : a-z = x
    · exact mem_insert.mpr (Or.inl (sub_eq_iff_eq_add.mp he))
    have hg : x < a-z := lt_of_le_of_ne (min'_le X (a-z) hu) (Ne.symm he)
    have hl := hg.trans_le (sub_le_self a hz)
    exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨hl.ne',hx⟩,
      mem_shift.mpr (mem_erase.mpr ⟨he,hu⟩)⟩)
  exact (card_le_card h).trans (card_insert_le _ _)

theorem truncate (X : Finset G) (s : ℕ) (hs : s ≤ X.card) :
    ∃ Y : Finset G, Y.card = s ∧ ∀ z, displacementLoss Y z ≤ displacementLoss X z := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases hs.eq_or_lt with he|hl
    · exact ⟨X,he.symm,fun _ => le_rfl⟩
    have hn := card_pos.mp (lt_of_le_of_lt (Nat.zero_le s) hl)
    let Y := X.erase (X.min' hn)
    have hy : Y.card = X.card-1 := card_erase_of_mem (min'_mem _ _)
    obtain ⟨Z,hz,step⟩ := ih Y (erase_ssubset (min'_mem _ _)) (by omega)
    refine ⟨Z,hz,fun z => (step z).trans ?_⟩
    have h : overlap X z ≤ overlap Y z + 1 := by
      rcases le_total 0 z with hp|hp
      · exact positive_erase hn z hp
      · simpa only [overlap_neg] using positive_erase hn (-z) (neg_nonneg.mpr hp)
    unfold displacementLoss
    omega

theorem popular (X : Finset G) (k : ℕ) (hk : 0 < k) (hx : 2*k ≤ X.card)
    (D : Finset G) (hd : ∀ z ∈ D, displacementLoss X z ≤ k) :
    D.card ≤ 4*k := by
  obtain ⟨Y,hy,hl⟩ := truncate X _ hx
  have hw : ∀ z ∈ D, k ≤ overlap Y z := by
    intro z hz
    have hu := (hl z).trans (hd z hz)
    unfold displacementLoss at hu
    omega
  have hp := pairs Y D k hw
  rw [hy,show 2*k*(2*k) = 4*k*k by ring] at hp
  exact Nat.le_of_mul_le_mul_right hp hk

theorem popular_scaled (X : Finset G) {b r : ℕ} (hb : 0 < b) (hn : b+r = X.card) (j : ℕ)
    (D : Finset G) (hd : D ⊆ deltas X) (hl : ∀ z ∈ D, displacementLoss X z ≤ b+j) :
    D.card*r ≤ X.card * (b+j) * (2*(j+1) + if j = 0 then 2 else 0) := by
  by_cases sm : 2*(b+j) ≤ X.card
  · have hs := popular X (b+j) (by omega) sm D hl
    have ha : 4 ≤ 2*(j+1) + if j = 0 then 2 else 0 := by split <;> omega
    calc
      D.card*r ≤ (4*(b+j))*X.card := Nat.mul_le_mul hs (by omega)
      _ = X.card*(b+j)*4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  have hw : ∀ z ∈ D, max 1 (r-j) ≤ overlap X z := by
    intro z hz
    have h₁ : 0 < overlap X z := card_pos.mpr (mem_deltas.mp (hd hz)).2
    have h₂ := hl z hz
    unfold displacementLoss at h₂
    omega
  have hr : r ≤ max 1 (r-j) * (j+1) := by
    by_cases hj : j < r
    · have hq : 1 ≤ r-j := by omega
      rw [max_eq_right hq,mul_add,mul_one]
      have := Nat.mul_le_mul_right j hq
      omega
    · rw [max_eq_left (by omega),one_mul]
      omega
  calc
    D.card*r ≤ D.card * (max 1 (r-j) * (j+1)) := Nat.mul_le_mul_left _ hr
    _ ≤ X.card*X.card*(j+1) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (pairs X D _ hw)
    _ ≤ X.card*(2*(b+j))*(j+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = X.card*(b+j)*(2*(j+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)


end Grid.OverlapBound
