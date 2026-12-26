import Grid.SharpUniform
import Grid.EstimatesPartialCount
import Mathlib.Algebra.Order.Ring.Pow

/-! Bounds by total span for the shift-set expression for the search count. -/
namespace Grid.Estimates
open Finset
variable {d : ℕ} {n h : Fin d → ℤ}

def totalSpan (n h : Fin d → ℤ) := ∑ i, deficits n h i

theorem dimension_le_width (hn : ∀ i, 2 ≤ n i) (l : Fin d) :
    2^d ≤ 2*area n l := by
  have ha : 2^((univ.erase l : Finset (Fin d)).card) ≤ area n l := by
    rw [← prod_const]
    apply prod_le_prod' (fun j _ => (Int.le_toNat (by have := hn j; omega)).mpr (by exact hn j))
  rw [card_erase_of_mem (mem_univ l),card_univ,Fintype.card_fin] at ha
  have hd : 0 < d := Nat.zero_lt_of_lt l.isLt
  calc
    2^d = 2^(d-1+1) := congrArg (fun e => 2^e) (by omega)
    _ = 2 * 2^(d-1) := by rw [pow_succ, mul_comm]
    _ ≤ 2*area n l := Nat.mul_le_mul_left 2 ha

theorem deficit_bound (i : Fin d) :
    deficits n h i ≤ totalSpan n h :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem volume_place_span (hh : h ∈ screen n) :
    volume (n-h+1) ≤ 2^totalSpan n h := by
  rw [← places,places_by_deficits hh,totalSpan,← prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun j _ => twoPow (deficits n h j))

private theorem side_ratio (l j : Fin d) (hl : ∀ i, n i ≤ n l) (hh : h ∈ screen n) :
    ((h j).toNat : ℚ) / (n j).toNat ≤ (1-(1:ℚ)/(n l).toNat)^deficits n h j := by
  let k := deficits n h j
  let a := (n j).toNat
  let b := (h j).toNat
  let N := (n l).toNat
  have ha : 0 < (a:ℚ) := by
    exact_mod_cast toNat_pos ((mem_screen.mp hh j).1.trans (mem_screen.mp hh j).2)
  have haN : (a:ℚ) ≤ N := by exact_mod_cast Int.toNat_le_toNat (hl j)
  have hN : 0 < (N:ℚ) := ha.trans_le haN
  have hab : (b:ℚ) + k = a := by
    obtain ⟨hl,hu⟩ := mem_screen.mp hh j
    have := Int.toNat_sub_of_le hu
    have := Int.toNat_of_nonneg (by omega : 0 ≤ h j)
    have := Int.toNat_of_nonneg (by omega : 0 ≤ n j)
    exact_mod_cast (show b+k=a by dsimp [k, deficits, b, a]; omega)
  have hbase : 0 ≤ (1:ℚ)-1/N := by
    have h : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by exact_mod_cast hN)
    rw [sub_nonneg,div_le_one hN]
    exact h
  change (b:ℚ)/a ≤ (1-(1:ℚ)/N)^k
  calc
    _ = 1 - (k:ℚ)/a := by field_simp [ha.ne']; linarith only [hab]
    _ ≤ 1 - (k:ℚ)/N :=
      sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) ha haN) 1
    _ ≤ _ := by
      have hh := one_add_mul_sub_le_pow (show (-1:ℚ) ≤ 1-1/N by linarith only [hbase]) k
      convert hh using 1
      ring

private theorem product_ratio (l : Fin d) (hl : ∀ i, n i ≤ n l) (hh : h ∈ screen n) :
    (volume h : ℚ) / volume n ≤ (1-(1:ℚ)/(n l).toNat)^totalSpan n h := by
  unfold volume totalSpan
  rw [Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun j _ => by positivity) (fun j _ => side_ratio l j hl hh)

/-- A box with total deficit at least seven, in a rectangle with longest side
at least three, loses at least eleven quarters of a cross-section. -/
theorem high_span_loss (l : Fin d) (hl : ∀ i, n i ≤ n l) (hN : 3 ≤ (n l).toNat)
    (hh : h ∈ screen n) (hk : 7 ≤ totalSpan n h) :
    11 * area n l ≤ 4 * (volume n - volume h) := by
  let N := (n l).toNat
  let t := area n l
  let x := (1:ℚ)-1/N
  have hNq : (3:ℚ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℚ) := by linarith
  have htp : 0 < (t:ℚ) := by
    exact_mod_cast area_pos (mem_screen.mpr fun j =>
      ⟨(mem_screen.mp hh j).1.trans (mem_screen.mp hh j).2,le_rfl⟩) l
  have hx : (2/3:ℚ) ≤ x := by
    dsimp [x]
    have hi : (1:ℚ)/N ≤ 1/3 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hNq
    linarith only [hi]
  have hx₀ : 0 ≤ x := (by norm_num : (0:ℚ) ≤ 2/3).trans hx
  have hx₁ : x ≤ 1 := sub_le_self _ (by positivity)
  have hs : (11/4:ℚ) ≤ ∑ j ∈ range 7, x^j := by
    apply le_trans _ (sum_le_sum (fun j _ => pow_le_pow_left (by norm_num) hx j))
    norm_num [Finset.sum_range_succ]
  have hv : (volume n : ℚ) = (N:ℚ)*t := by
    exact_mod_cast (area_volume n l).symm
  have hp := product_ratio l hl hh
  change (volume h : ℚ) / volume n ≤ x^totalSpan n h at hp
  have hp' := hp.trans (pow_le_pow_of_le_one hx₀ hx₁ hk)
  rw [div_le_iff (show 0 < (volume n : ℚ) by rw [hv]; positivity),hv] at hp'
  have hg := geometric x 7
  have h1x : 1-x = 1/(N:ℚ) := by dsimp [x]; ring
  rw [h1x] at hg
  have hd := mul_le_mul_of_nonneg_right hs (show 0 ≤ (t:ℚ) by positivity)
  have he : (∑ j ∈ range 7, x^j) * t = (N:ℚ)*t - x^7*((N:ℚ)*t) := by
    rw [mul_one_div, div_eq_iff hNp.ne'] at hg
    rw [hg]
    ring
  rw [he] at hd
  have hf : (11:ℚ)*t ≤ 4*((volume n:ℚ)-volume h) := by
    rw [hv]
    calc
      _ = 4*((11/4:ℚ)*t) := by ring
      _ ≤ 4*((N:ℚ)*t-x^7*((N:ℚ)*t)) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hp' _) (by norm_num)
  rw [← Nat.cast_sub (volume_mono hh)] at hf
  exact_mod_cast hf

end Grid.Estimates
