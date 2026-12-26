import Grid.Corrections

/-! Binary cubes. An elementary product inequality replaces the convexity
argument for intermediate boxes in Appendix C.3. We index dimensions by
d+1, so t = 2^d and n = 2t. -/
namespace Grid.Cube
open Finset Estimates
def side (d : ℕ) : Fin (d+1) → ℤ := fun _ => 2
def width (d : ℕ) := 2^d
variable {d : ℕ} {h : Fin (d+1) → ℤ}

theorem size (d : ℕ) : volume (side d) = 2*width d := by
  simp [volume,side,width,pow_succ']

theorem positive (d : ℕ) (i : Fin (d+1)) : 1 ≤ side d i := by change (1:ℤ) ≤ 2; decide

theorem full (d : ℕ) : side d ∈ screen (side d) :=
  mem_screen.mpr fun i => ⟨positive d i,le_rfl⟩
theorem unit (d : ℕ) : 1 ∈ screen (side d) :=
  mem_screen.mpr fun i => ⟨le_rfl,positive d i⟩

theorem area_eq (d : ℕ) (i : Fin (d+1)) : area (side d) i = width d := by
  have e := area_volume (side d) i
  rw [size] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e

theorem partition_size (hh : h ∈ screen (side d)) :
    volume h * places (side d) h = 2*width d := by
  rw [← size,places,volume,volume,volume,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hx := mem_screen.mp hh i
  change 1 ≤ h i ∧ h i ≤ 2 at hx
  rw [Pi.add_apply,Pi.one_apply,Pi.sub_apply]
  rcases (show h i = 1 ∨ h i = 2 by omega) with he|he <;> rw [he] <;> rfl

theorem box_small (hh : h ∈ screen (side d)) (he : h ≠ side d) : volume h ≤ width d := by
  have h₁ := (places_multiple hh).mpr he
  have h₂ := Nat.mul_le_mul_left (volume h) h₁
  rw [partition_size hh] at h₂
  omega

theorem box_large (hh : h ∈ screen (side d)) (he : h ≠ 1) : 2 ≤ volume h := by
  obtain ⟨i,hi⟩ : ∃ i, h i ≠ 1 := by
    by_contra hf
    exact he (funext fun i => by by_contra e; exact hf ⟨i,e⟩)
  have := mem_screen.mp hh i
  have h₂ : 2 ≤ (h i).toNat := Int.lt_toNat.mpr (by simp; omega)
  rw [← area_volume h i]
  exact h₂.trans (Nat.le_mul_of_pos_right _ (area_pos hh i))

theorem middle_bound (hh : h ∈ screen (side d)) (he : h ≠ 1) (hf : h ≠ side d) :
    volume h + places (side d) h ≤ width d + 2 := by
  have h₁ := box_large hh he
  have h₂ := (places_multiple hh).mpr hf
  nlinarith only [partition_size hh,show 2 ≤ places (side d) h from h₂,h₁]

theorem unit_H (d : ℕ) : H 3 (1 : Fin (d+1) → ℤ) = 2 := by
  have e : Longitudinal.rod (0 : Fin (d+1)) 0 = 1 := by
    ext; simp [Longitudinal.rod]
  rw [← e,Longitudinal.H_rod _ _ _ (by decide)]
  rfl

theorem unit_places (d : ℕ) : places (side d) 1 = volume (side d) := by
  simp [places]

theorem term_bound (hh : h ∈ screen (side d)) (he : h ≠ 1) :
    0 ≤ partialTerm (side d) h ∧
    partialTerm (side d) h ≤ (3:ℚ)^(width d + 2)/3^volume (side d) := by
  refine ⟨(term_bounds hh).1,?_⟩
  by_cases hf : h = side d
  · rw [hf,partialTerm_full]; positivity
  have hv : (H 3 h:ℚ) ≤ 3^volume h := by exact_mod_cast H_bound h 3 (by decide)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (H 3 h:ℚ)*3^places (side d) h := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by norm_num : (0:ℚ) ≤ 2)).trans (pow_le_pow_left (by norm_num) (by norm_num) _))
      (by positivity)
    _ ≤ 3^volume h * 3^places (side d) h := mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right (by norm_num) (middle_bound hh he hf)


/-- Separate the two one-cell templates, without an asymptotic assumption. -/
theorem partial_count (d : ℕ) :
    let c := counts (side d)
    let n := volume (side d)
    0 ≤ c.r-c.a - 2*(2^n-2)/3^n ∧
    c.r-c.a - 2*(2^n-2)/3^n ≤ (n:ℚ)*3^(width d+2)/3^n := by
  let X := screen (side d)
  let f := partialTerm (side d)
  have e : (counts (side d)).r-(counts (side d)).a = ∑ h ∈ X, f h := term_sum _
  have g : f 1 = 2*(2^volume (side d)-2)/3^volume (side d) := by
    dsimp only [f,partialTerm]
    rw [unit_H,unit_places,Nat.cast_ofNat]
  dsimp only
  rw [e,← g,← add_sum_erase _ _ (unit d),add_sub_cancel_left]
  refine ⟨sum_nonneg (fun _ hh => (term_bound (mem_erase.mp hh).2 (mem_erase.mp hh).1).1),?_⟩
  have h := sum_le_card_nsmul (X.erase 1) f _ (fun h hh =>
    (term_bound (mem_erase.mp hh).2 (mem_erase.mp hh).1).2)
  rw [nsmul_eq_mul] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  have hc : (X.erase 1).card ≤ volume (side d) :=
    (card_le_card (erase_subset _ _)).trans (screen_card _).le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem spanning_le (h : Fin (d+1) → ℤ) : spanningBlack h ≤ 3^volume h := by
  have hu := sum_le_sum_of_subset_of_nonneg (mask_subset h)
    (f:=fun D => (1:ℕ)^D.card * 2^((box h).card-D.card)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pow_mul_eq_add_pow] at hu
  simpa only [one_pow,one_mul,box_card,show (1:ℕ)+2=3 from rfl] using hu

theorem numerator_bound (d : ℕ) :
    (sample (screen (side d)) ∩ good (screen (side d))).card ≤
      (volume (side d) - 1) * 3^width d := by
  have he := sample_numerator (positive d)
  rw [theorem10_good,← add_sum_erase _ _ (full d),add_comm] at he
  rw [Nat.add_left_cancel he]
  have hh := sum_le_card_nsmul ((screen (side d)).erase (side d)) spanningBlack (3^width d)
    (fun h hj => (spanning_le h).trans (Nat.pow_le_pow_right (by decide)
      (box_small (mem_erase.mp hj).2 (mem_erase.mp hj).1)))
  rw [card_erase_of_mem (full d),screen_card,smul_eq_mul] at hh
  exact hh

end Grid.Cube
