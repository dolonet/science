import Grid.UniformLimitsTall
import Grid.RectWhiteCount
import Grid.WhiteProbability

/-! The invariant probabilities in the tall-rectangle regime. A single
white invariant table is possible per shape of the start set. -/
namespace Grid.Estimates
open Finset
variable {d : ℕ} {n : Fin d → ℤ}

theorem white_count_bound (X : Finset (Fin d → ℤ)) :
    (White.invariantWhiteTables X).card ≤ 2^X.card := by
  letI := Isolation.lexOrder d
  let o := axes (Fin d)
  classical
  have he : White.invariantWhiteTables X = (shapes o X).biUnion (White.gap X) := by
    ext f
    rw [White.invariantWhiteTables,mem_filter,start_union o,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨⟨T,ht,hf⟩,he,hc⟩
      exact ⟨T,ht,mem_filter.mpr ⟨hf,he,hc⟩⟩
    · rintro ⟨T,ht,hf⟩
      obtain ⟨hf,he,hc⟩ := mem_filter.mp hf
      exact ⟨⟨T,ht,hf⟩,he,hc⟩
  have hc : (shapes o X).card ≤ 2^X.card := by
    unfold shapes
    exact (card_image_le).trans (by rw [card_subsets]; exact Nat.sub_le _ _)
  rw [he]
  refine card_biUnion_le.trans ?_
  have hw := sum_le_card_nsmul (shapes o X) (fun T => (White.gap X T).card) 1
    (fun _ ht => White.gap_le_one ht)
  simpa only [nsmul_eq_mul,mul_one] using hw.trans (by simpa only [nsmul_eq_mul,mul_one] using hc)

theorem invariant_sample_numerator {X : Finset (Fin d → ℤ)}
    {U : Finset (Finset (Finset (Fin d → ℤ)))} (hU : U ⊆ searches X) :
    (White.stablePart X U).card = (U ∩ good X).card + (U ∩ White.invariantWhiteTables X).card := by
  classical
  have he : White.stablePart X U = (U ∩ good X) ∪ (U ∩ White.invariantWhiteTables X) := by
    ext f
    rw [White.stablePart,White.invariantWhiteTables,mem_filter,mem_union,mem_inter,mem_inter,
      mem_filter,mem_good]
    constructor
    · rintro ⟨hf,hc⟩
      by_cases he : ∅ ∈ f
      · exact Or.inr ⟨hf,hU hf,he,hc⟩
      obtain ⟨A,B,T,h,rfl⟩ := mem_searches.mp (hU hf)
      exact Or.inl ⟨hf,⟨A,B,T,h,rfl⟩,dictionary_table.mpr ⟨he,hc⟩⟩
    · rintro (⟨hf,⟨A,B,T,_,rfl⟩,hd⟩ | ⟨hf,_,_,hc⟩)
      · exact ⟨hf,(dictionary_table.mp hd).2⟩
      · exact ⟨hf,hc⟩
  have hdis : Disjoint (U ∩ good X) (U ∩ White.invariantWhiteTables X) := by
    refine disjoint_left.mpr ?_
    intro f h₁ h₂
    obtain ⟨⟨A,B,T,_,rfl⟩,hd⟩ := mem_good.mp (mem_inter.mp h₁).2
    exact (dictionary_table.mp hd).1 (mem_filter.mp (mem_inter.mp h₂).2).2.1
  rw [he,card_union_of_disjoint hdis]

/-- The extra contribution to any sample numerator, divided by the total
number of ternary labellings, lies between zero and beta to the window size. -/
theorem invariant_extra_bound (U : Finset (Finset (Finset (Fin d → ℤ)))) :
    let extra := ((U ∩ White.invariantWhiteTables (screen n)).card : ℚ)/3^volume n
    0 ≤ extra ∧ extra ≤ rho (volume n) := by
  refine ⟨by positivity,?_⟩
  have hc := (card_le_card (inter_subset_right (s₁:=U)
    (s₂:=White.invariantWhiteTables (screen n)))).trans (white_count_bound (screen n))
  rw [screen_card] at hc
  change _ ≤ (2/3:ℚ)^volume n
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

noncomputable def invariantMovableFraction (n : Fin d → ℤ) :=
  ((White.stablePart (screen n) (sample (screen n))).card:ℚ)/(sample (screen n)).card

noncomputable def invariantMultipleFraction (n : Fin d → ℤ) :=
  ((White.stablePart (screen n) (multipleSample (screen n))).card:ℚ)/(multipleSample (screen n)).card

namespace TallRectangles

variable (R : TallRectangles)

private theorem movable_sub_search (j : ℕ) : sample (screen (R.size j)) ⊆ searches (screen (R.size j)) :=
  fun _ hf => mem_searches.mpr (mem_sample.mp hf).1

private theorem multiple_sub_search (j : ℕ) :
    multipleSample (screen (R.size j)) ⊆ searches (screen (R.size j)) := by
  intro f hf
  obtain ⟨A,B,T,h,e,_⟩ := mem_multiple.mp hf
  exact mem_searches.mpr ⟨A,B,T,h,e⟩

private theorem multiple_denominator (j : ℕ) :
    ((multipleSample (screen (R.size j))).card:ℚ)/3^volume (R.size j) = R.multiple j := by
  let n := R.size j
  have hx : (screen n).Nonempty := ⟨n, mem_screen.mpr fun i => ⟨R.positive j i,le_rfl⟩⟩
  have h := multiple_card (axes (Fin (R.dim j))) hx
  rw [screen_card] at h
  have hc : ((multipleSample (screen n)).card:ℚ) + 3^volume n =
      (searches (screen n)).card + 1 := by exact_mod_cast h
  have hp : (3:ℚ)^volume n ≠ 0 := by positivity
  have hh := congrArg (fun z : ℚ => z/(3:ℚ)^volume n) hc
  change _ = (counts n).r-1+mu (volume n)
  rw [counts,mu,div_pow,one_pow]
  simp only [add_div, div_self hp] at hh
  linarith only [hh]

theorem invariant_numerator_equivalent
    (U : (j : ℕ) → Finset (Finset (Finset (Fin (R.dim j) → ℤ))))
    (hU : ∀ j, U j ⊆ searches (screen (R.size j)))
    (hgood : ∀ j, ((U j ∩ good (screen (R.size j))).card:ℚ)/3^volume (R.size j) = R.valid j) :
    Equivalent (fun j => ((White.stablePart (screen (R.size j)) (U j)).card:ℚ)/3^volume (R.size j)) R.S := by
  apply equivalent_of_span_rate R.growth (K:=tallCountK+1041) (by norm_num [tallCountK]) R.S_pos
  intro j
  rw [invariant_sample_numerator (hU j),Nat.cast_add,add_div,hgood j]
  let extra := ((U j ∩ White.invariantWhiteTables (screen (R.size j))).card:ℚ)/3^volume (R.size j)
  let Q := spanRate^(R.width j/4)
  have he : 0 ≤ extra ∧ extra ≤ rho (volume (R.size j)) := invariant_extra_bound (U j)
  have hw : rho (volume (R.size j)) ≤ Q*R.S j :=
    (white_mass_small (R.axis j) (R.long j)).trans
      (mul_le_mul_of_nonneg_left (face_sum_at_axis (R.axis j) (by norm_num))
        (pow_nonneg spanRate_pos.le _))
  have hQ : 0 ≤ Q*R.S j := mul_nonneg (pow_nonneg spanRate_pos.le _) (R.S_pos j).le
  have ⟨h₁,h₂⟩ : -((tallCountK+1040)*Q*R.S j) ≤ R.valid j-R.S j ∧
      R.valid j-R.S j ≤ (tallCountK+1040)*Q*R.S j :=
    abs_le.mp (tall_numerator_relative (R.sides j) (R.axis j) (R.longest j) (R.long j))
  change |R.valid j+extra-R.S j| ≤ (tallCountK+1041)*Q*R.S j
  rw [abs_le]
  exact ⟨by linarith only [h₁,he.1,hQ], by linarith only [h₂,he.2,hw]⟩

theorem invariant_movable :
    Equivalent (fun j => invariantMovableFraction (R.size j)) (fun j => R.S j/(2*R.B j)) := by
  let U := fun j => sample (screen (R.size j))
  let I := fun j => ((White.stablePart (screen (R.size j)) (U j)).card:ℚ)/3^volume (R.size j)
  have hI : Equivalent I R.S :=
    R.invariant_numerator_equivalent U R.movable_sub_search
      (fun j => (sample_ratios (R.positive j) (R.volume_gt_one j)).1)
  have he : (fun j => invariantMovableFraction (R.size j)) = fun j => I j / R.movable j := by
    funext j
    unfold movable
    rw [← (sample_ratios (R.positive j) (R.volume_gt_one j)).2.1]
    dsimp only [I,U,invariantMovableFraction]
    exact (div_div_div_cancel_right _ (by positivity)).symm
  rw [he]
  exact quotient_equivalent hI R.movable_equivalent

theorem invariant_multiple :
    Converges (fun j => invariantMultipleFraction (R.size j)) 1 := by
  let U := fun j => multipleSample (screen (R.size j))
  let I := fun j => ((White.stablePart (screen (R.size j)) (U j)).card:ℚ)/3^volume (R.size j)
  have hI : Equivalent I R.S :=
    R.invariant_numerator_equivalent U R.multiple_sub_search (by
      intro j
      have hh : 1 < (screen (R.size j)).card := by rw [screen_card]; exact R.volume_gt_one j
      dsimp only [U]
      rw [shared_numerator (axes (Fin (R.dim j))) hh]
      exact (sample_ratios (R.positive j) (R.volume_gt_one j)).1)
  have he : (fun j => invariantMultipleFraction (R.size j)) = fun j => I j / R.multiple j := by
    funext j
    rw [← R.multiple_denominator j]
    dsimp only [I,U,invariantMultipleFraction]
    exact (div_div_div_cancel_right _ (by positivity)).symm
  rw [he]
  exact quotient_same hI R.multiple_equivalent

end TallRectangles
end Grid.Estimates
