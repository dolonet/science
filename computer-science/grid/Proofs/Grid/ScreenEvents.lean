import Grid.Bonferroni
/-! Identifying the union of missed faces and the sample spaces it excludes. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

theorem lower_union (n : ι → ℤ) (l : ι) :
    (box n).powerset \ shapes (axes ι) (screen n) =
    univ.biUnion (fun j => missWall n (j,false)) := by
  ext D
  rw [mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨hd,h⟩
    by_contra hf
    have hh : ∀ i, D ∈ hit (box n) (face0 n i 0) := fun i =>
      mem_sdiff.mpr ⟨hd,fun he => hf ⟨i,mem_univ _,he⟩⟩
    obtain ⟨x,hx,_⟩ := (mem_hit.mp (hh l)).2
    exact h (hit_shape ⟨x,hx⟩ hh (mem_powerset.mp hd))
  · rintro ⟨i,_,hm⟩
    exact ⟨powerset_mono.mpr (sdiff_subset _ _) hm,
      fun h => (mem_sdiff.mp (lower_hit h i)).2 hm⟩

theorem mask_union (n : ι → ℤ) (l : ι) :
    (box n).powerset \ masks n = univ.biUnion (missWall n) := by
  apply Subset.antisymm
  · refine (mask_cover n l).trans ?_
    intro D hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    rcases mem_union.mp hi with h|h
    · exact mem_biUnion.mpr ⟨(i,false),mem_univ _,h⟩
    · exact mem_biUnion.mpr ⟨(i,true),mem_univ _,h⟩
  · intro D hd
    obtain ⟨⟨i,b⟩,_,hi⟩ := mem_biUnion.mp hd
    have hs := mem_powerset.mp hi
    refine mem_sdiff.mpr ⟨mem_powerset.mpr (hs.trans (sdiff_subset _ _)),?_⟩
    intro hm
    obtain ⟨hne,hl,hr⟩ := masks_iff.mp hm
    have ex : ∃ x ∈ D, x i = wall n i b := by
      cases b
      · obtain ⟨x,hx,h⟩ := (low_spec hne i).1
        exact ⟨x,hx,by simpa [hl,wall] using h⟩
      · obtain ⟨x,hx,h⟩ := (high_spec hne i).1
        exact ⟨x,hx,by simp [← hr,wall,sides,h]⟩
    obtain ⟨x,hx,e⟩ := ex
    exact (mem_sdiff.mp (hs hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hs hx)).1,e⟩)

def gx (n : ι → ℤ) : ℚ := (spanningBlack n : ℚ)/3^volume n

theorem gx_weight (n : ι → ℤ) :
    gx n = ∑ D ∈ masks n, weight 1 2 (3^(box n).card) (box n) D := by
  simp [gx,spanningBlack,weight,box_card,sum_div]

theorem gx_hull (n : ι → ℤ) : gx n = ∑ D ∈ masks n, hullWeight n D := by
  rw [gx_weight]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨_,hl,hr⟩ := masks_iff.mp hd
  have hh : hull D = box n := by rw [hull,hl,← hr,box,sides,add_sub_cancel_right]
  rw [hullWeight,hh]

variable {d : ℕ} {n : Fin d → ℤ}

theorem lower_events (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) :
    EventBounds d (exponent (n l).toNat (area n l)) (1/3)
      (faceSum (area n) (1/3)) (1-(counts n).a) := by
  have h := event_estimate hn l hl hN (fun j => (j,false))
    (fun _ _ h => (Prod.mk.inj h).1) (by norm_num : (0:ℚ) < 2) zero_le_one _
    (fun _ hd => mem_powerset.mpr (shape_in_box hd)) (lower_union n l)
  simp only [Fintype.card_fin,show (2:ℚ)+1 = 3 by norm_num,weight,one_pow,mul_one,
    box_card,← sum_div] at h
  simp only [counts,window_count_full (axes (Fin d)),Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  exact h

theorem black_events (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) :
    EventBounds (2*d) (exponent (n l).toNat (area n l)) beta
      (2*faceSum (area n) beta) (1-gx n) := by
  have h := event_estimate hn l hl hN id Function.injective_id
    zero_lt_one (by norm_num : (0:ℚ) ≤ 2) _ (mask_subset n) (mask_union n l)
  rw [gx_weight]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    show (1:ℚ)+2 = 3 by norm_num,id_eq,Nat.mul_comm d 2] at h
  rw [Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum] at h
  exact h

end Grid
