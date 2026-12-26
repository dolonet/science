import Grid.IsolationCountsBoxes

/-!
# Integer computation of the spanning black-support count

Multiplication by the fixed factor 2^n clears all denominators, including
those of intermediate entries. The final division is exact.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem scaled_passes (l : List ι) (n : ℕ) (f : (ι → ℕ) → ℤ)
    (g : (ι → ℕ) → ℚ) (h : ι → ℕ)
    (eq : ∀ x ≤ h, (f x : ℚ) = 2^n * g x) :
    ((passes l f h : ℤ) : ℚ) = 2^n * passes l g h := by
  induction l generalizing f g with
  | nil => exact eq h le_rfl
  | cons i l ih =>
    rw [passes,passes]
    apply ih
    intro x hx
    have hu := (prev_le i x).trans hx
    unfold diff
    simp only [Int.cast_sub,eq x hx,eq _ hu,eq _ ((prev_le i _).trans hu),mul_sub]

def inputG (n : ℕ) (x : ι → ℕ) : ℤ :=
  3 ^ (∏ i, x i) * 2 ^ (n - ∏ i, x i) - 2^n

theorem input_scaled (n : ℕ) (x : ι → ℕ) (le : (∏ i, x i) ≤ n) :
    (inputG n x : ℚ) = (2:ℚ)^n * ((3/2:ℚ)^(∏ i, x i) - 1) := by
  let m := ∏ i, x i
  have he : (2:ℚ)^(n-m) * 2^m = 2^n := by rw [← pow_add,Nat.sub_add_cancel le]
  change (((3:ℤ)^m * 2^(n-m)-2^n : ℤ) : ℚ) = 2^n * ((3/2:ℚ)^m - 1)
  push_cast
  rw [mul_sub,mul_one,div_pow, ← mul_div_assoc]
  congr 1
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_assoc,he,mul_comm]

/-- At each positive index h the computed integer is the desired
spanning count multiplied by the power of two for the omitted cells. -/
theorem integer_black (n : ℕ) (h : ι → ℕ) (pos : ∀ i, 0 < h i)
    (le : (∏ i, h i) ≤ n) :
    passes univ.toList (inputG n) h = 2^(n - ∏ i, h i) * (Gcount h : ℤ) := by
  have initial : ∀ x ≤ h, (inputG n x : ℚ) =
      (2:ℚ)^n * ((3/2:ℚ)^(∏ i, x i) - 1) := by
    intro x hx
    apply input_scaled
    exact le_trans (Finset.prod_le_prod' (fun i _ => hx i)) le
  have final := scaled_passes univ.toList n (inputG n)
    (fun x => (3/2:ℚ)^(∏ i, x i) - 1) h initial
  rw [proposition11 (3/2 : ℚ) h pos] at final
  apply (show Function.Injective (fun i : ℤ => (i : ℚ)) from Int.cast_injective)
  dsimp only
  rw [final,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,proposition11_black]
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem spanning_iff {h : ι → ℕ} {U : Finset (ι → ℤ)} :
    U ∈ spanning h ↔ U.Nonempty ∧ U ⊆ box h ∧ ∀ i,
      (∃ x ∈ U, x i = 0) ∧ (∃ x ∈ U, x i + 1 = (h i : ℤ)) := by
  constructor
  · intro hm
    obtain ⟨hs,he⟩ := mem_filter.mp hm
    obtain ⟨hn,hl,_⟩ := mem_shapes.mp hs
    refine ⟨hn,spanning_fits hm,?_⟩
    rw [← he]
    exact fun i => ⟨(extrema hn hl i).1,(extrema hn hl i).2.1⟩
  · rintro ⟨hn,hs,hf⟩
    have hl : low U = 0 := by
      funext i
      obtain ⟨⟨a,ha,ea⟩,_⟩ := hf i
      obtain ⟨⟨b,hb,eb⟩,le⟩ := low_spec hn i
      have hh := le a ha
      have hh' := (mem_box.mp (hs hb) i).1
      rw [Pi.zero_apply]
      omega
    refine mem_filter.mpr ⟨mem_shapes.mpr ⟨hn,hl,0,(fits_iff hn).mpr (by simpa)⟩,?_⟩
    funext i
    obtain ⟨_,⟨b,hb,eb⟩⟩ := hf i
    obtain ⟨_,⟨a,ha,ea⟩,ub⟩ := extrema hn hl i
    have hh := (mem_box.mp (hs ha) i).2
    have hh' := (ub b hb).2
    omega

end Grid.Differences

