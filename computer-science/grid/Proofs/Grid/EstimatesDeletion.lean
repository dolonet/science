import Grid.EstimatesRectangles
import Grid.EstimatesTail

/-! # Appendix C.3. Geometric loss under one and two shortenings -/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ} {i j : ι}

def shorten (n : ι → ℤ) (i : ι) := n - step i

@[simp] theorem shorten_same (n : ι → ℤ) (i : ι) : shorten n i i = n i - 1 :=
  by simp [shorten,step]

theorem shorten_ne (n : ι → ℤ) (h : j ≠ i) : shorten n i j = n j :=
  by simp [shorten,step,h]

theorem shorten_injective (n : ι → ℤ) : Function.Injective (shorten n) := by
  intro i j he
  by_contra h
  have hh := congrFun he i
  rw [shorten_same, shorten_ne n h] at hh
  omega

theorem shorten_mem (hn : ∀ j, 1 ≤ n j) (i : ι) :
    shorten n i ∈ screen n ↔ 1 < n i := by
  rw [mem_screen]
  constructor
  · intro h
    have := (h i).1
    rw [shorten_same] at this
    omega
  · intro h j
    by_cases hj : j = i
    · subst j; rw [shorten_same]; omega
    rw [shorten_ne n hj]
    exact ⟨hn j,le_rfl⟩

theorem shorten_area (n : ι → ℤ) (i : ι) : area (shorten n i) i = area n i := by
  apply prod_congr rfl
  intro j hj
  rw [shorten_ne n (mem_erase.mp hj).1]

theorem pred_length {x : ℤ} (hx : 1 ≤ x) : (x-1).toNat+1 = x.toNat := by
  have h := Int.toNat_sub_of_le hx
  have h' := Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) hx)
  omega

theorem shorten_volume (hn : ∀ j, 1 ≤ n j) (i : ι) :
    volume (shorten n i) + area n i = volume n := by
  rw [← area_volume _ i,← area_volume n i,shorten_same,shorten_area,
      ← Nat.succ_mul, Nat.succ_eq_add_one, pred_length (hn i)]

theorem shorten_places (n : ι → ℤ) (i : ι) : places n (shorten n i) = 2 := by
  unfold places volume
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, ((n - shorten n i + 1) j).toNat) = 1 := by
    apply prod_eq_one
    intro j hj
    simp [shorten_ne n (mem_erase.mp hj).1]
  rw [he]
  simp

theorem projection_shorten (n : ι → ℤ) (j i : ι) :
    projection j i (shorten n i) = projection j i n := by
  funext k
  by_cases hk : k = i
  · simp [projection,hk]
  simp [projection,shorten_ne n hk]

theorem half_area (hi : 1 < n i) (j : ι) :
    area n j ≤ 2*area (shorten n i) j := by
  by_cases hik : i = j
  · subst j
    rw [shorten_area]
    omega
  rw [← projection_volume n hik,← projection_volume (shorten n i) hik,
      projection_shorten,shorten_same,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hp := pred_length (show 1 ≤ n i by omega)
  have := toNat_pos (show 1 ≤ n i - 1 by omega)
  omega

theorem shorten_loss (hn : ∀ j, 1 ≤ n j) (l : ι) (hl : ∀ j, n j ≤ n l) (i j : ι) :
    exponent (n l).toNat (area n l) ≤ area n i + area (shorten n i) j := by
  by_cases hij : i = j
  · subst j
    rw [shorten_area,← two_mul]
    exact opposite_faces (area_le hn (hl i))
  let m := volume (projection j i n)
  let u := (n i-1).toNat
  let v := (n j-1).toNat
  have hu : u+1 = (n i).toNat := pred_length (hn i)
  have hv : v+1 = (n j).toNat := pred_length (hn j)
  have hu' := hu.le.trans (Int.toNat_le_toNat (hl i))
  have hv' := hv.le.trans (Int.toNat_le_toNat (hl j))
  have hm : volume n = (u+1)*(v+1)*m := by
    have h := projection_volume n hij
    change (n i).toNat*m = area n j at h
    rw [← area_volume n j,hu,hv,← h]
    ring
  have hm' : area n i = (v+1)*m := by
    apply Nat.eq_of_mul_eq_mul_left (toNat_pos (hn i))
    rw [area_volume,hm,hu,mul_assoc]
  have hm'' : area (shorten n i) j = u*m := by
    rw [← projection_volume _ hij,projection_shorten,shorten_same]
  rw [hm',hm'',← add_mul,show v+1+u=u+v+1 by omega]
  exact intersecting_faces hu' hv' ((area_volume n l).trans hm)

def deficits (n h : ι → ℤ) (i : ι) := (n i - h i).toNat

theorem h_loss (hh : h ∈ screen n) (i : ι) :
    deficits n h i * area n i ≤ volume n - volume h := by
  obtain ⟨hl,hu⟩ := mem_screen.mp hh i
  have he : deficits n h i + (h i).toNat = (n i).toNat := by
    unfold deficits
    have := Int.toNat_sub_of_le hu
    have := Int.toNat_of_nonneg (by omega : 0 ≤ h i)
    have := Int.toNat_of_nonneg (by omega : 0 ≤ n i)
    omega
  have hm : area h i ≤ area n i := prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun j _ => Int.toNat_le_toNat (mem_screen.mp hh j).2)
  have he' := congrArg (fun x => x * area n i) he
  dsimp only at he'
  rw [add_mul,area_volume n i] at he'
  have hv := Nat.mul_le_mul_left (h i).toNat hm
  rw [area_volume h i] at hv
  omega

theorem volume_mono (hh : h ∈ screen n) : volume h ≤ volume n :=
  prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun j _ => Int.toNat_le_toNat (mem_screen.mp hh j).2)

theorem sub_shorten (hh : h ∈ screen n) (he : h ≠ n) :
    ∃ i, 1 < n i ∧ h ∈ screen (shorten n i) := by
  obtain ⟨i,hi⟩ : ∃ i, h i ≠ n i := by
    by_contra hf
    exact he (funext fun i => by by_contra he; exact hf ⟨i,he⟩)
  obtain ⟨hl,hu⟩ := mem_screen.mp hh i
  refine ⟨i,by omega,mem_screen.mpr fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [shorten_same]
    exact ⟨hl,by omega⟩
  rw [shorten_ne n hj]
  exact mem_screen.mp hh j

theorem double_loss (hn : ∀ j, 1 ≤ n j) (l : ι) (hl : ∀ j, n j ≤ n l)
    (hh : h ∈ screen n) (he : h ≠ n) (hs : ∀ i, h ≠ shorten n i) :
    exponent (n l).toNat (area n l) ≤ volume n - volume h := by
  obtain ⟨i,hi,hu⟩ := sub_shorten hh he
  obtain ⟨j,_,hv⟩ := sub_shorten hu (hs i)
  have hn' := fun k => (mem_screen.mp ((shorten_mem hn i).mpr hi) k).1
  have := shorten_volume (n:=n) hn i
  have := shorten_volume (n:=shorten n i) hn' j
  have := volume_mono hv
  have := shorten_loss (n:=n) hn l hl i j
  omega

theorem places_by_deficits (hh : h ∈ screen n) :
    places n h = ∏ i, (deficits n h i + 1) := by
  unfold places volume
  apply prod_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply,deficits]
  have hu := (mem_screen.mp hh i).2
  have hv := Int.toNat_sub_of_le hu
  have hw := Int.toNat_of_nonneg (show 0 ≤ n i - h i + 1 by omega)
  omega

theorem places_pos (hh : h ∈ screen n) : 0 < places n h := by
  rw [places_by_deficits hh]
  exact prod_pos fun _ _ => Nat.succ_pos _

theorem places_le (hh : h ∈ screen n) :
    places n h ≤ (volume n - volume h)+1 := by
  have hb : ∀ s : Finset ι, (∏ i ∈ s, (h i).toNat) + (∏ i ∈ s, (deficits n h i+1))
              ≤ (∏ i ∈ s, (n i).toNat)+1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi,prod_insert hi]
      obtain ⟨hl,hu⟩ := mem_screen.mp hh i
      have hp := prod_pos (f:=fun i => (h i).toNat) (s:=s)
        (fun i _ => toNat_pos (mem_screen.mp hh i).1)
      have hq := prod_pos (f:=fun i => deficits n h i+1) (s:=s)
        (fun _ _ => Nat.succ_pos _)
      have hx := @append_axis _ _ _ ((h i-1).toNat) (deficits n h i) hp hq ih
      have he : (h i-1).toNat + deficits n h i + 1 = (n i).toNat := by
        unfold deficits
        have := Int.toNat_sub_of_le hl
        have := Int.toNat_sub_of_le hu
        have := Int.toNat_of_nonneg (show 0 ≤ n i by omega)
        omega
      rw [pred_length hl,he] at hx
      rw [mul_comm,mul_comm (deficits n h i+1),mul_comm (n i).toNat]
      exact hx
  rw [places_by_deficits hh]
  unfold volume
  have := hb univ
  omega

end Grid.Estimates
