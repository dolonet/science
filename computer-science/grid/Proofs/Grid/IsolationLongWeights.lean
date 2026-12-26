import Grid.IsolationLong
import Grid.EstimatesRectangles

/-!
# Appendix C.1. Exact masses and bounds for the individual summands
-/

namespace Grid.Longitudinal
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ} {i : ι}

theorem dual_mem (hh : h ∈ screen n) : n-h+1 ∈ screen n := by
  apply mem_screen.mpr
  intro k
  have := mem_screen.mp hh k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
  omega

theorem dual_twice (n h : ι → ℤ) : n-(n-h+1)+1 = h := by
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
  omega

theorem dual_sum (n : ι → ℤ) :
    (searches (screen n)).card =
      ∑ h ∈ screen n, H 2 (n-h+1) * (3^volume h - 1) := by
  rw [theorem10_dual]
  apply sum_bij (fun h _ => n-h+1)
  · exact fun _ hh => dual_mem hh
  · intro h _ h' _ e
    rw [← dual_twice n h,← dual_twice n h',e]
  · exact fun h hh => ⟨_,dual_mem hh,dual_twice n h⟩
  · intro h _
    rw [dual_twice,places]

def patchWeight (n h : ι → ℤ) : ℚ := 2^volume h / 2^volume n

def searchWeight (n h : ι → ℤ) : ℚ :=
  (H 2 (n-h+1) : ℚ) * ((3^volume h - 1) / 3^volume n)

theorem patch_total (n : ι → ℤ) :
    ((Grid.patches n).card : ℚ) / 2^volume n = ∑ h ∈ screen n, patchWeight n h := by
  rw [theorem10_patches,Nat.cast_sum,Finset.sum_div]
  exact sum_congr rfl fun h _ => by simp [patchWeight]

theorem search_total (n : ι → ℤ) :
    ((searches (screen n)).card : ℚ) / 3^volume n = ∑ h ∈ screen n, searchWeight n h := by
  rw [dual_sum,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro h _
  have ge : 1 ≤ (3:ℕ)^volume h := Nat.one_le_pow _ 3 (by decide)
  rw [Nat.cast_mul,Nat.cast_sub ge,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_div_assoc]
  rfl

theorem volume_le (hh : h ∈ screen n) : volume h ≤ volume n :=
  prod_le_prod' fun k _ => Int.toNat_le_toNat (mem_screen.mp hh k).2

theorem cross_le (hh : h ∈ screen n) (i : ι) : area h i ≤ area n i :=
  prod_le_prod' fun k _ => Int.toNat_le_toNat (mem_screen.mp hh k).2

theorem placements_aux (hh : h ∈ screen n) (s : Finset ι) :
    (∏ k ∈ s, (h k).toNat) + (∏ k ∈ s, ((n-h+1) k).toNat) ≤
      (∏ k ∈ s, (n k).toNat) + 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hB : 0 < ∏ l ∈ s, (h l).toNat := prod_pos fun l _ =>
      toNat_pos (mem_screen.mp hh l).1
    have hP : 0 < ∏ l ∈ s, ((n-h+1) l).toNat := prod_pos fun l _ =>
      toNat_pos (mem_screen.mp (dual_mem hh) l).1
    let a := (h k).toNat-1
    let b := ((n-h+1) k).toNat-1
    have ha : a+1 = (h k).toNat :=
      Nat.sub_add_cancel (toNat_pos (mem_screen.mp hh k).1)
    have hb : b+1 = ((n-h+1) k).toNat :=
      Nat.sub_add_cancel (toNat_pos (mem_screen.mp (dual_mem hh) k).1)
    have hc : a+b+1 = (n k).toNat := by
      have h' := mem_screen.mp hh k
      have he : (h k).toNat + ((n-h+1) k).toNat = (n k).toNat + 1 := by
        apply Int.ofNat_inj.mp
        rw [Int.natCast_add,Int.natCast_add,Int.toNat_of_nonneg (by omega : 0 ≤ h k),
          Int.toNat_of_nonneg (by simp; omega : 0 ≤ (n-h+1) k),
          Int.toNat_of_nonneg (by omega : 0 ≤ n k)]
        simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
        omega
      omega
    have step := append_axis (a:=a) (b:=b) hB hP ih
    rw [ha,hb,hc] at step
    rw [prod_insert hk,prod_insert hk,prod_insert hk,mul_comm (h k).toNat,
      mul_comm ((n-h+1) k).toNat,mul_comm (n k).toNat]
    exact step

theorem placements_le (hh : h ∈ screen n) :
    volume (n-h+1) ≤ (volume n - volume h) + 1 := by
  have x : volume h + volume (n-h+1) ≤ volume n + 1 := placements_aux hh univ
  omega

theorem H2_bound (h : ι → ℤ) : H 2 h ≤ 2 ^ volume h := by
  have hs : masks h ⊆ (box h).powerset :=
    fun _ hu => mem_powerset.mpr (mem_subsets.mp (mem_filter.mp hu).1).2
  have hc := card_le_card hs
  rw [card_powerset,box_card] at hc
  simpa [H] using hc


theorem power_ratio (b : ℚ) (hb : 0 < b) {m n : ℕ} (hm : m ≤ n) :
    b^m / b^n = (1/b)^(n-m) := by
  rw [div_pow,one_pow,div_eq_div_iff (by positivity) (by positivity),← pow_add,
    Nat.add_sub_of_le hm,one_mul]

theorem patch_majorant (n : ι → ℤ) :
    ∀ h ∈ screen n, 0 ≤ patchWeight n h ∧ patchWeight n h ≤ 2*beta^(volume n - volume h) := by
  intro h hh
  rw [patchWeight,power_ratio 2 (by norm_num) (volume_le hh)]
  exact ⟨by positivity,patch_box _⟩

theorem search_majorant (n : ι → ℤ) :
    ∀ h ∈ screen n, 0 ≤ searchWeight n h ∧ searchWeight n h ≤ 2*beta^(volume n - volume h) := by
  intro h hh
  have hp : (1:ℚ) ≤ 3^volume h := one_le_pow_of_one_le (by norm_num) _
  have hnn : (0:ℚ) ≤ 3^volume h - 1 := sub_nonneg.mpr hp
  have he : (H 2 (n-h+1) : ℚ) ≤ 2^volume (n-h+1) := by exact_mod_cast H2_bound (n-h+1)
  unfold searchWeight
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg hnn (by positivity))
  calc
    _ ≤ (2:ℚ)^volume (n-h+1) * (3^volume h / 3^volume n) :=
      mul_le_mul he
        (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) (by positivity))
        (div_nonneg hnn (by positivity)) (by positivity)
    _ = (2:ℚ)^volume (n-h+1) / 3^(volume n-volume h) := by
      rw [power_ratio 3 (by norm_num) (volume_le hh),div_pow,one_pow,
        ← mul_div_assoc,mul_one]
    _ ≤ _ := search_box (placements_le hh)

theorem slice_ratio (n : ι → ℤ) (i : ι) (b : ℚ) (hb : 0 < b)
    {j : ℕ} (hj : j ∈ range (n i).toNat) :
    b^volume (slice n i j) / b^volume n = ((1/b)^area n i)^j := by
  have eq : volume (slice n i j) + area n i * j = volume n := by
    rw [slice_volume,← area_volume n i,mul_comm (area n i) j,← add_mul,
      Nat.sub_add_cancel (mem_range.mp hj).le]
  rw [← eq,power_ratio b hb (Nat.le_add_right ..),← pow_mul,Nat.add_sub_cancel_left]

theorem patch_main (hn : ∀ k, 1 ≤ n k) (i : ι) :
    ∑ h ∈ (screen n).filter (fun h => area h i = area n i), patchWeight n h =
    ∑ j ∈ range (n i).toNat, lam (area n i)^j := by
  rw [sum_slices hn]
  exact sum_congr rfl fun _ hj => slice_ratio n i 2 (by norm_num) hj

theorem search_main (hn : ∀ k, 1 ≤ n k) (i : ι) :
    ∑ h ∈ (screen n).filter (fun h => area h i = area n i), searchWeight n h =
    ∑ j ∈ range (n i).toNat, endpoints j *
      (mu (area n i)^j - mu (area n i)^(n i).toNat) := by
  rw [sum_slices hn]
  apply sum_congr rfl
  intro j hj
  rw [searchWeight,show n-slice n i j+1 = rod i j from dual_slice n i j,H_endpoints,
    sub_div,slice_ratio n i 3 (by norm_num) hj]
  have e : (1:ℚ)/3^volume n = mu (area n i)^(n i).toNat := by
    rw [mu,← pow_mul,mul_comm (area n i),area_volume,div_pow,one_pow]
  rw [e,mu]

end Grid.Longitudinal

