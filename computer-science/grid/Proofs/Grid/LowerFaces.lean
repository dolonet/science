import Grid.FaceMasks

/-! From normalized supports to the two lower-face estimates. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

theorem shape_in_box (hd : D ∈ shapes (axes ι) (screen n)) : D ⊆ box n := by
  intro x hx
  have he := (mem_shapes.mp hd).1
  have hl : low D = 0 := (mem_shapes.mp hd).2.1
  apply mem_box.mpr
  intro j
  have h := mem_rect.mp (subset_hull he hx) j
  have := (mem_screen.mp (shape_bounds hd) j).2
  simp only [hl,Pi.zero_apply] at h
  simp only [sides,Pi.add_apply,Pi.one_apply] at this
  omega

theorem lower_hit (hd : D ∈ shapes (axes ι) (screen n)) (i : ι) :
    D ∈ hit (box n) (face0 n i 0) := by
  have hl : low D = 0 := (mem_shapes.mp hd).2.1
  obtain ⟨x,hx,e⟩ := (low_spec (mem_shapes.mp hd).1 i).1
  have hs := shape_in_box hd
  exact mem_hit.mpr ⟨hs,x,hx,mem_filter.mpr ⟨hs hx,by simpa [hl] using e⟩⟩

theorem hit_shape (hne : D.Nonempty) (hh : ∀ i, D ∈ hit (box n) (face0 n i 0))
    (hs : D ⊆ box n) : D ∈ shapes (axes ι) (screen n) := by
  have hl : low D = 0 := by
    funext j
    obtain ⟨_,x,hx,he⟩ := mem_hit.mp (hh j)
    obtain ⟨⟨y,hy,ey⟩,le⟩ := low_spec hne j
    exact le_antisymm ((le _ hx).trans (mem_filter.mp he).2.le)
      (ey ▸ (mem_box.mp (hs hy) j).1)
  apply mem_shapes.mpr
  refine ⟨hne,hl,1,?_⟩
  rw [feasible_rectangle hne,hl,sub_zero]
  apply mem_rect.mpr
  intro j
  obtain ⟨y,hy,ey⟩ := (high_spec hne j).1
  have := (mem_box.mp (hs hy) j).2
  simp only [Pi.one_apply,Pi.sub_apply]
  omega

def escaped (n : ι → ℤ) (i : ι) (a : ι → ℤ) :=
  (activeAxes n i).biUnion fun j => (box n \ face0 n j (a j)).powerset

theorem hit_active (_hn : ∀ j, 1 ≤ n j) (i : ι) (a : ι → ℤ)
    (ha : a ∈ box n) (hs : D ⊆ box n) (hne : D.Nonempty)
    (he : D ∉ escaped n i a) (hj : j ≠ i) : D ∈ hit (box n) (face0 n j (a j)) := by
  by_cases hjn : 1 < n j
  · have hm : j ∈ activeAxes n i :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hj,mem_univ _⟩,hjn⟩
    exact mem_sdiff.mpr ⟨mem_powerset.mpr hs,fun e => he (mem_biUnion.mpr ⟨j,hm,e⟩)⟩
  · obtain ⟨x,hx⟩ := hne
    have := mem_box.mp (hs hx) j
    have := mem_box.mp ha j
    exact mem_hit.mpr ⟨hs,x,hx,mem_filter.mpr ⟨hs hx,by omega⟩⟩

theorem escaped_mass (hn : ∀ j, 1 ≤ n j) (i : ι) {x : ι → ℤ} (hx : x ∈ box n)
    {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∑ D ∈ escaped n i x, weight a b ((a+b)^(box n).card) (box n) D) ≤
    faceBudget (n i).toNat (activeAxes n i).card (b/(a+b)) := by
  have hp : 0 < a+b := by linarith
  refine (weighted_union _ _ _ (wt_nonneg ha.le hb (by positivity) (box n))).trans ?_
  refine le_trans (sum_le_sum (g:=fun j => (b/(a+b))^area n j) ?_)
    (transverse_faces hn i (by positivity) (by rw [div_le_iff hp]; linarith))
  intro j _
  rw [wt_miss_ratio _ _ hp (face0_sub ..),
    face0_card hn (mem_box.mp hx j).1 (mem_box.mp hx j).2]

theorem zero_box (hn : ∀ j, 1 ≤ n j) : (0 : ι → ℤ) ∈ box n :=
  mem_box.mpr fun j => ⟨le_rfl, hn j⟩


theorem escaped_shape (hn : ∀ j, 1 ≤ n j) (i : ι)
    (hd : D ∈ hit (box n) (face0 n i 0)) (he : D ∉ escaped n i 0) :
    D ∈ shapes (axes ι) (screen n) := by
  obtain ⟨hs,x,hx,_⟩ := mem_hit.mp hd
  refine hit_shape ⟨x,hx⟩ (fun j => ?_) hs
  by_cases hj : j = i
  · exact hj.symm ▸ hd
  · exact hit_active hn i 0 (zero_box hn) hs ⟨x,hx⟩ he hj

theorem lower_estimate (hn : ∀ j, 1 ≤ n j) (i : ι) {a : ℚ} (ha : 0 < a) :
    let V := (∑ D ∈ shapes (axes ι) (screen n), a^D.card)/(a+1)^volume n
    0 ≤ (1-(1/(a+1))^area n i)-V ∧
    (1-(1/(a+1))^area n i)-V ≤ faceBudget (n i).toNat (activeAxes n i).card (1/(a+1)) := by
  let w := weight a 1 ((a+1)^(box n).card) (box n)
  have hw : ∀ D, 0 ≤ w D := wt_nonneg ha.le zero_le_one (by positivity) _
  have hu := wt_hit_ratio a 1 (by positivity) (face0_sub n i 0)
  rw [face0_card hn le_rfl (hn i)] at hu
  have he : (∑ D ∈ shapes (axes ι) (screen n), w D) =
      (∑ D ∈ shapes (axes ι) (screen n), a^D.card)/(a+1)^volume n := by
    simp [w,weight,box_card,sum_div]
  have hs : shapes (axes ι) (screen n) ⊆ hit (box n) (face0 n i 0) :=
    fun _ hd => lower_hit hd i
  have hf : hit (box n) (face0 n i 0) \ shapes (axes ι) (screen n) ⊆ escaped n i 0 := by
    intro D hd
    by_contra hb
    exact (mem_sdiff.mp hd).2 (escaped_shape hn i (mem_sdiff.mp hd).1 hb)
  dsimp only
  rw [← he,← hu,← sum_sdiff_eq_sub hs]
  exact ⟨sum_nonneg fun D _ => hw D, (sum_le_sum_of_subset_of_nonneg hf
    (fun D _ _ => hw D)).trans (escaped_mass hn i (zero_box hn) ha zero_le_one)⟩

theorem theorem12_figures (hn : ∀ j, 1 ≤ n j) (i : ι) (hN : 2 ≤ (n i).toNat) :
    let V := ((figures (axes ι) (screen n)).card : ℚ) / 2^volume n;
    -(1/2:ℚ)^(n i).toNat ≤ V - (1-lam (area n i)) ∧ V - (1-lam (area n i)) ≤ 0 := by
  have h := lower_estimate hn i (by norm_num : (0:ℚ) < 1)
  have e := faceBudget_le hN (activeAxes n i).card (by norm_num : (0:ℚ) ≤ 1/2)
    (by norm_num [beta])
  dsimp only [lam]
  rw [window_count_figures]
  simp only [show (1:ℚ)+1=2 by norm_num, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  constructor <;> linarith only [h.1,h.2,e]

theorem theorem12_full (hn : ∀ j, 1 ≤ n j) (i : ι) (hN : 2 ≤ (n i).toNat) :
    let A := ((fullSearches (screen n)).card : ℚ) / 3^volume n;
    -(1/3:ℚ)^(n i).toNat ≤ A - (1-mu (area n i)) ∧ A - (1-mu (area n i)) ≤ 0 := by
  have h := lower_estimate hn i (by norm_num : (0:ℚ) < 2)
  have e := faceBudget_le hN (activeAxes n i).card (by norm_num : (0:ℚ) ≤ 1/3)
    (by norm_num [beta])
  dsimp only [mu]
  rw [window_count_full (axes ι)]
  push_cast
  simp only [show (2:ℚ)+1=3 by norm_num] at h
  constructor <;> linarith only [h.1,h.2,e]

end Grid
