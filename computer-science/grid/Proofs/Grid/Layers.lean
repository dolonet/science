import Grid.LowerFaces
/-! Partition black supports by the last occupied layer. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

def trim (n : ι → ℤ) (i : ι) (k : ℕ) : ι → ℤ := Function.update n i (n i - k)
def gap (n : ι → ℤ) (i : ι) (D : Finset (ι → ℤ)) := (n i - 1 - high D i).toNat
def firstLayer (n : ι → ℤ) (i : ι) := hit (box n) (face0 n i 0)
def endLayers (n : ι → ℤ) (i : ι) := firstLayer n i ∩ hit (box n) (face0 n i (n i-1))

@[simp] theorem trim_here (n : ι → ℤ) (i : ι) (k : ℕ) : trim n i k i = n i - k :=
  by simp [trim,Function.update]
theorem trim_else (n : ι → ℤ) (k : ℕ) (h : j ≠ i) : trim n i k j = n j :=
  by simp [trim,Function.update,h]

theorem trim_pos (hn : ∀ j, 1 ≤ n j) {k : ℕ} (hk : k < (n i).toNat) :
    ∀ j, 1 ≤ trim n i k j := by
  intro j
  by_cases e : j = i
  · rw [e,trim_here]; have := Int.lt_toNat.mp hk; omega
  · rw [trim_else _ _ e]; exact hn j

theorem trim_area (n : ι → ℤ) (i : ι) (k : ℕ) : area (trim n i k) i = area n i :=
  prod_congr rfl fun j hj => by rw [trim_else n k (mem_erase.mp hj).1]

theorem trim_volume {k : ℕ} (hk : k < (n i).toNat) :
    volume (trim n i k) + area n i * k = volume n := by
  have e := Int.lt_toNat.mp hk
  rw [← area_volume _ i,← area_volume _ i,trim_area,trim_here,
    mul_comm (area n i),← add_mul,show (n i - k).toNat + k = (n i).toNat by
      apply Int.ofNat_injective; change (↑((n i - k).toNat + k) : ℤ) = ↑(n i).toNat; rw [Int.natCast_add,Int.toNat_of_nonneg (by omega : 0 ≤ n i - k),Int.toNat_of_nonneg (by omega : 0 ≤ n i)]; omega]

theorem first_ends (hd : D ∈ firstLayer n i) :
    0 ≤ high D i ∧ high D i < n i := by
  obtain ⟨hs,x,hx,_⟩ := mem_hit.mp hd
  obtain ⟨y,hy,e⟩ := (high_spec ⟨x,hx⟩ i).1
  exact e ▸ mem_box.mp (hs hy) i

theorem gap_lt (hd : D ∈ firstLayer n i) : gap n i D < (n i).toNat := by
  have := first_ends hd
  unfold gap; rw [Int.lt_toNat,Int.toNat_of_nonneg (by omega)]; omega

theorem first_fiber {k : ℕ} (_hk : k < (n i).toNat) :
    (firstLayer n i).filter (fun D => gap n i D = k) = endLayers (trim n i k) i := by
  ext D
  rw [mem_filter,endLayers,mem_inter]
  constructor
  · rintro ⟨hd,hk'⟩
    have hu := first_ends hd
    obtain ⟨hs,x,hx,he⟩ := mem_hit.mp hd
    obtain ⟨⟨y,hy,ey⟩,hh⟩ := high_spec ⟨x,hx⟩ i
    have eq := congrArg Int.ofNat hk'
    change ((n i - 1 - high D i).toNat : ℤ) = k at eq
    rw [Int.toNat_of_nonneg (by omega)] at eq
    have hm : D ⊆ box (trim n i k) := by
      intro z hz
      apply mem_box.mpr
      intro j
      refine ⟨(mem_box.mp (hs hz) j).1,?_⟩
      by_cases e : j = i
      · rw [e,trim_here]; have := hh z hz; omega
      · rw [trim_else _ _ e]; exact (mem_box.mp (hs hz) j).2
    exact ⟨mem_hit.mpr ⟨hm,x,hx,mem_filter.mpr ⟨hm hx,(mem_filter.mp he).2⟩⟩,
      mem_hit.mpr ⟨hm,y,hy,mem_filter.mpr ⟨hm hy,by rw [trim_here]; omega⟩⟩⟩
  · rintro ⟨hf,he⟩
    obtain ⟨hs,x,hx,ex⟩ := mem_hit.mp hf
    obtain ⟨_,y,hy,ey⟩ := mem_hit.mp he
    have hm : D ⊆ box n := by
      intro z hz
      apply mem_box.mpr
      intro j
      have := mem_box.mp (hs hz) j
      by_cases e : j = i
      · rw [e,trim_here] at this; rw [e]; omega
      · rwa [trim_else _ _ e] at this
    refine ⟨mem_hit.mpr ⟨hm,x,hx,mem_filter.mpr ⟨hm hx,(mem_filter.mp ex).2⟩⟩,?_⟩
    have hu := first_ends hf
    have e := (mem_filter.mp ey).2
    have := (high_spec ⟨x,hx⟩ i).2 y hy
    rw [trim_here] at hu e
    unfold gap; apply Int.ofNat_injective; change (↑(n i - 1 - high D i).toNat : ℤ) = k; rw [Int.toNat_of_nonneg (by omega)]; omega


theorem endLayers_mass (hn : ∀ j, 1 ≤ n j) (i : ι) :
    (∑ D ∈ endLayers n i, weight 1 2 (3^(box n).card) (box n) D) =
    if n i = 1 then 1-rho (area n i) else (1-rho (area n i))^2 := by
  have ht := hn i
  have hl := face0_sub n i 0
  have hr := face0_sub n i (n i-1)
  have hc := face0_card hn (i:=i) (a:=0) le_rfl ht
  have hc' := face0_card hn (i:=i) (a:=n i-1) (by omega) (by omega)
  unfold endLayers firstLayer rho beta
  rw [← show (1:ℚ)+2 = 3 by norm_num]
  split
  next he =>
    rw [show n i-1 = 0 by omega,inter_self,wt_hit_ratio _ _ (by norm_num) hl,hc]
  next he =>
    have dis : Disjoint (face0 n i 0) (face0 n i (n i-1)) := by
      apply disjoint_left.mpr
      intro x hx hy
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    rw [wt_hit_pair _ _ _ hl hr,div_self (by positivity),
      ← wt_miss _ _ _ hl,← wt_miss _ _ _ hr,← wt_miss _ _ _ (union_subset hl hr),
      wt_miss_ratio _ _ (by norm_num) hl,wt_miss_ratio _ _ (by norm_num) hr,
      wt_miss_ratio _ _ (by norm_num) (union_subset hl hr),
      card_union_of_disjoint dis,hc,hc',pow_add]
    ring

def slabWeight (n : ι → ℤ) (i : ι) (D : Finset (ι → ℤ)) :=
  weight 1 2 (3^(box n).card) (box (trim n i (gap n i D))) D

theorem slab_fiber (hn : ∀ j, 1 ≤ n j) {k : ℕ} (hk : k < (n i).toNat) :
    (∑ D ∈ (firstLayer n i).filter (fun D => gap n i D = k), slabWeight n i D) =
    (if n i - k = 1 then 1-rho (area n i) else (1-rho (area n i))^2) *
      mu (area n i)^k := by
  have e := endLayers_mass (trim_pos hn hk) i
  rw [trim_area,trim_here,← first_fiber hk] at e
  rw [← e,sum_mul]
  refine sum_congr rfl fun D hd => ?_
  rw [slabWeight,(mem_filter.mp hd).2,weight,weight,box_card,box_card,
    ← trim_volume hk,pow_add,mu,← pow_mul,div_pow,one_pow]
  ring


theorem slab_total (hn : ∀ j, 1 ≤ n j) {s : ℕ} (hN : (n i).toNat = s+1) :
    (∑ D ∈ firstLayer n i, slabWeight n i D) =
      twoLayers s (mu (area n i)) (rho (area n i)) := by
  have he : n i = ↑s+1 := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hN
    simpa [Int.toNat_of_nonneg (show 0 ≤ n i by have := hn i; omega)] using this
  have hm : ∀ D ∈ firstLayer n i, gap n i D ∈ range (s+1) := by
    intro D hd
    exact mem_range.mpr (hN ▸ gap_lt hd)
  rw [← sum_fiberwise_of_maps_to hm, sum_range_succ,twoLayers,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [slab_fiber hn (show k < (n i).toNat by omega),if_neg (by omega)]
  · rw [slab_fiber hn (show s < (n i).toNat by omega),if_pos (by omega)]

theorem slab_subset (_hd : D ∈ firstLayer n i) :
    box (trim n i (gap n i D)) ⊆ box n := by
  intro x hx
  apply mem_box.mpr
  intro j
  have he := mem_box.mp hx j
  by_cases e : j = i
  · rw [e,trim_here] at he; rw [e]; omega
  · rwa [trim_else _ _ e] at he

theorem slab_hull (hd : D ∈ firstLayer n i) :
    hull D ⊆ box (trim n i (gap n i D)) := by
  obtain ⟨hs,x,hx,_⟩ := mem_hit.mp hd
  have hne : D.Nonempty := ⟨x,hx⟩
  have he := first_ends hd
  intro y hy
  apply mem_box.mpr
  intro j
  obtain ⟨w,hw,ew⟩ := (low_spec hne j).1
  obtain ⟨z,hz,ez⟩ := (high_spec hne j).1
  have := mem_rect.mp hy j
  have := mem_box.mp (hs hw) j
  have := mem_box.mp (hs hz) j
  by_cases e : j = i
  · subst j
    rw [trim_here,gap,Int.toNat_of_nonneg (by omega)]
    omega
  · rw [trim_else _ _ e]; omega

theorem slab_full (hn : ∀ j, 1 ≤ n j) (hd : D ∈ firstLayer n i)
    (hl : D ∉ escaped n i 0) (hu : D ∉ escaped n i (n-1)) :
    D ∈ shapes (axes ι) (screen n) ∧ hull D = box (trim n i (gap n i D)) := by
  have hs := escaped_shape hn i hd hl
  have he := first_ends hd
  refine ⟨hs,?_⟩
  rw [shape_hull hs]
  congr 1
  funext j
  rw [sides,Pi.add_apply,Pi.one_apply]
  by_cases hj : j = i
  · subst j
    rw [trim_here,gap,Int.toNat_of_nonneg (by omega)]
    omega
  · rw [trim_else n _ hj]
    have hm : n-1 ∈ box n := by
      apply mem_box.mpr
      intro k
      simp only [Pi.sub_apply,Pi.one_apply]; have := hn k; omega
    obtain ⟨h,x,hx,ex⟩ := mem_hit.mp (hit_active hn i _ hm (shape_in_box hs)
      (mem_shapes.mp hs).1 hu hj)
    have := (mem_filter.mp ex).2
    simp only [Pi.sub_apply,Pi.one_apply] at this
    obtain ⟨⟨y,hy,ey⟩,le⟩ := high_spec (mem_shapes.mp hs).1 j
    have := le _ hx
    have := mem_box.mp (h hy) j
    omega

end Grid
