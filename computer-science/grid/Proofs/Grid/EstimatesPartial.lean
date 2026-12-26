import Grid.EstimatesPartialCount
import Grid.EstimatesMaskLoss
import Grid.EstimatesSamples

/-! # Appendix C.3. Single-layer and multiple-layer errors for actual searches -/

namespace Grid.Estimates
open Finset
variable {d : ℕ} {n h : Fin d → ℤ}

theorem scale_by_loss {a b k : ℕ} (h : a+k=b) (x : ℚ) :
    x / 3^b = (x / 3^a) * (1/3:ℚ)^k := by
  rw [← h,pow_add,div_pow,one_pow,div_mul_div_comm,mul_one]

theorem term_bounds (hh : h ∈ screen n) :
    0 ≤ partialTerm n h ∧ partialTerm n h ≤
      2^places n h * (1/3:ℚ)^(volume n-volume h) := by
  have hp : (2:ℚ) ≤ 2^places n h := by
    simpa using pow_le_pow_right (by norm_num : (1:ℚ) ≤ 2) (places_pos hh)
  have hv := volume_mono hh
  have hm : (H 3 h:ℚ) ≤ 3^volume h := by exact_mod_cast H_bound h 3 (by decide)
  have hu : 0 ≤ (2:ℚ)^places n h - 2 := sub_nonneg.mpr hp
  unfold partialTerm
  constructor
  · positivity
  rw [scale_by_loss (Nat.add_sub_of_le hv)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff (by positivity),mul_comm ((2:ℚ)^places n h)]
  exact mul_le_mul hm (by linarith) hu (by positivity)

theorem tailMass (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l)
    (k : Fin d → ℕ) :
    0 ≤ tail n k ∧ MultiMass (area n l) (exponent (n l).toNat (area n l)) k (tail n k) := by
  unfold tail
  by_cases hk : recoverBox n k ∈ other n
  · rw [if_pos hk]
    let h := recoverBox n k
    obtain ⟨hh,ho⟩ := mem_sdiff.mp hk
    have hu := term_bounds hh
    refine ⟨hu.1,?_⟩
    by_cases he : h = n
    · exact Or.inl (he ▸ partialTerm_full n : partialTerm n h = 0)
    have hs : ∀ i, h ≠ shorten n i := by
      intro i e
      have ha : shorten n i ∈ screen n := e ▸ hh
      exact ho (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,(shorten_mem hn i).mp ha⟩,e.symm⟩)
    have hp : places n h = ∏ i, (k i+1) := by
      rw [places_by_deficits hh,deficits_recover]
    refine Or.inr ⟨volume n - volume h,double_loss hn l hl hh he hs,?_,?_,?_⟩
    · intro i
      have he := h_loss hh i
      rw [deficits_recover] at he
      exact (Nat.mul_le_mul_left (k i) (area_le hn (hl i))).trans he
    · rw [← hp]
      exact hu.2
    · apply hu.2.trans
      rw [div_pow,one_pow,← mul_div_assoc,mul_one]
      exact search_box (places_le hh)
  · rw [if_neg hk]
    exact ⟨le_rfl,Or.inl rfl⟩

theorem unit_area {i : Fin d} (hi : n i = 1) : area n i = volume n := by
  simpa [hi] using area_volume n i

theorem single_loss (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l)
    (hN : 2 ≤ (n l).toNat) (i : Fin d) :
    0 ≤ (1/3:ℚ)^area n i - single n i ∧
    (1/3:ℚ)^area n i - single n i ≤
      2*d*(1/3:ℚ)^exponent (n l).toNat (area n l) := by
  unfold single
  by_cases hi : 1 < n i
  · rw [if_pos hi,scale_by_loss (shorten_volume (n:=n) hn i),
      ← one_sub_mul]
    have hn' : ∀ j, 1 ≤ shorten n i j :=
      fun j => (mem_screen.mp ((shorten_mem hn i).mpr hi) j).1
    have hu := H_loss (n:=shorten n i) hn' l
    constructor
    · exact mul_nonneg hu.1 (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right hu.2 (by positivity))
    rw [mul_assoc,mul_assoc,sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hs := sum_le_card_nsmul univ
      (fun j => (1/3:ℚ)^area (shorten n i) j * (1/3:ℚ)^area n i)
      ((1/3:ℚ)^exponent (n l).toNat (area n l)) (by
        intro j _
        dsimp only
        rw [mul_comm,← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (shorten_loss hn l hl i j))
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using hs
  · rw [if_neg hi,sub_zero,unit_area (le_antisymm (not_lt.mp hi) (hn i)),← area_volume n l]
    refine ⟨by positivity,?_⟩
    have hd : (1:ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
    exact (mu_volume hN (area n l)).trans
      (le_mul_of_one_le_left (by unfold mu; positivity) (by linarith))

def remove (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l)
    (hN : 2 ≤ (n l).toNat) (i : Fin d) :
    Shortening d (exponent (n l).toNat (area n l)) (1/3) ((1/3:ℚ)^area n i) (single n i) where
  missed := fun _ => (1/3:ℚ)^exponent (n l).toNat (area n l)
  loss := by simpa [nsmul_eq_mul] using single_loss hn l hl hN i
  bound := fun _ => ⟨_,le_rfl,le_rfl⟩

/-- Explicit first correction for the number of partial searches. All
hypotheses refer to the rectangle, with no counting inputs. -/
theorem partialError_rectangles (hn : ∀ i, 1 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l)
    (hN : 2 ≤ (n l).toNat) (ht : d ≤ area n l) :
    |(searches (screen n)).card / (3:ℚ)^volume n -
    (fullSearches (screen n)).card / (3:ℚ)^volume n -
    2*faceSum (area n) (1/3)| ≤ errPartial d * mu (exponent (n l).toNat (area n l)) := by
  obtain ⟨h₁,h₂⟩ := shortening_sum (f:=area n) (single:=single n)
    (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num) (remove hn l hl hN)
  have h₃ := multi_tail ht (exponent_range hN).2
    (x:=tail n) (N:=(n l).toNat) (fun k _ => (tailMass hn l hl k).2)
  have h₄ := sum_nonneg (s:=Fintype.piFinset (fun _ : Fin d => range (n l).toNat))
    (f:=tail n) (fun k _ => (tailMass hn l hl k).1)
  unfold errPartial mu
  have h₅ : 0 ≤ (d:ℚ)^2*(1/3:ℚ)^(exponent (n l).toNat (area n l)) := by positivity
  rw [partialCount hn l hl,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

end Grid.Estimates
