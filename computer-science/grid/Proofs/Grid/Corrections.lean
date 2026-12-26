import Grid.Free
import Grid.EstimatesShortFaces
import Grid.EstimatesLimits

/-! First-order terms and sample estimates for the actual rectangular counts. -/
namespace Grid
open Finset Estimates
variable {d : ℕ} {n : Fin d → ℤ}

theorem strip_counts (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hN : 2 ≤ (n l).toNat) :
    Strips (n l).toNat (area n l) (counts n) := by
  obtain ⟨_,_,u⟩ := theorem12 hn l hN
  have ht := area_pos (mem_screen.mpr fun i => ⟨hn i,le_rfl⟩) l
  exact strips ht u (corner hn) (class_counts n).2.2 (by dsimp only [counts]; positivity)

noncomputable def faceData (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) (ht : d ≤ area n l) :
    FaceData (n l).toNat (area n l) (area n) (counts n) (gx n) where
  longest := hN
  width := ht
  faces := fun j => area_le hn (hl j)
  oneFace := ⟨l,rfl⟩
  lower := lower_events hn l hl hN
  black := black_events hn l hl hN
  upperFree := by simpa only [Fintype.card_fin] using upper_free hn l hl
  single := Estimates.single n
  remove := Estimates.remove hn l hl hN
  tail := Estimates.tail n
  mass := fun k _ => tailMass hn l hl k
  partialCount := partialCount hn l hl
  corner := corner hn
  classes := class_counts n

/-- Uniform in the side lengths beyond the explicit threshold t ≥ d.
The power exponent is the ceiling of (2−1/N)t. -/
theorem corollary13 (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) (ht : d ≤ area n l) :
    let c := counts n
    let e := exponent (n l).toNat (area n l)
    (∀ y : ℚ, c.a ≤ y → y ≤ c.r →
      |1-c.g/y-2*faceSum (area n) beta| ≤ errG d * rho e) ∧
    |(c.r-c.a)/c.r - 2*faceSum (area n) (1/3)| ≤ errP d * mu e := by
  have D := faceData hn l hl hN ht
  exact ⟨fun _ => first_correction D,partial_correction D⟩

theorem corollary14 (hn : ∀ j, 1 ≤ n j) (l : Fin d) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) (ht : d ≤ area n l) :
    let c := counts n
    let S := faceSum (area n) (1/3)
    let B := 2*faceSum (area n) beta
    let r := rho (area n l / 2)
    |c.g-gx n-S| ≤ samplesK d * (r*S) ∧
    |c.r-gx n-mu (volume n)-B| ≤ samplesK d * (r*B) ∧
    |c.r-1+mu (volume n)-S| ≤ samplesK d * (r*S) := by
  have D := faceData hn l hl hN ht
  have h := Estimates.movable D
  have h' := many_placements D
  rw [area_volume] at h h'
  exact ⟨numerator D (shortFaces hn l hl rfl rfl),h,h'⟩

/-- The numerators and denominators of the movable sample are sizes of
sets of truth tables, so repeated descriptions do not bias the sample. -/
theorem sample_ratios (hn : ∀ j, 1 ≤ n j) (hx : 1 < volume n) :
    let X := screen n
    ((sample X ∩ good X).card : ℚ) / 3^volume n = (counts n).g - gx n ∧
    ((sample X).card : ℚ) / 3^volume n = (counts n).r - gx n - mu (volume n) ∧
    ((sample X ∩ good X).card : ℚ) / (sample X).card =
      ((counts n).g-gx n)/((counts n).r-gx n-mu (volume n)) := by
  have a : ((sample (screen n) ∩ good (screen n)).card : ℚ) / 3^volume n =
      (counts n).g - gx n := by
    rw [eq_sub_iff_add_eq,counts,gx,← sample_numerator hn,Nat.cast_add,add_div]
  have b : ((sample (screen n)).card : ℚ) / 3^volume n =
      (counts n).r - gx n - mu (volume n) := by
    dsimp only [counts,gx,mu]
    rw [← sample_denominator hn hx,Nat.cast_add,Nat.cast_add,Nat.cast_one,div_pow,one_pow]
    ring
  refine ⟨a,b,?_⟩
  dsimp only
  rw [← a,← b,div_div_div_cancel_right _ (by positivity)]

end Grid
