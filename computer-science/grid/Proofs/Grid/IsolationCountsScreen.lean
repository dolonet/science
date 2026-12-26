import Grid.IsolationCountsSweep
import Grid.Enumeration

/-!
# Proposition 11 with the precise masks and counts of Theorem 10

The transforms operate on integer arrays. Conversion from nonnegative
lengths to the signed coordinates of the screen does not change any mask.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n h : ι → ℤ}

def lengths (h : ι → ℤ) := fun i => (h i).toNat

theorem same_box (hh : h ∈ screen n) : box (lengths h) = Grid.box h := by
  ext x
  rw [mem_box,Grid.box,mem_rect]
  apply forall_congr'
  intro i
  have := mem_screen.mp hh i
  simp only [lengths,Int.toNat_of_nonneg (by omega : 0 ≤ h i),Pi.zero_apply,
    Pi.sub_apply,Pi.one_apply]
  omega

theorem same_masks (hh : h ∈ screen n) : spanning (lengths h) = masks h := by
  ext D
  rw [spanning_iff,same_box hh,masks_iff]
  constructor
  · rintro ⟨hd,hb,hf⟩
    refine ⟨hd,?_,?_⟩
    · funext i
      obtain ⟨a,ha,ea⟩ := (hf i).1
      obtain ⟨⟨b,hb',eb⟩,le⟩ := low_spec hd i
      exact le_antisymm ((le a ha).trans ea.le) (eb ▸ (mem_rect.mp (hb hb') i).1)
    · funext i
      obtain ⟨a,ha,ea⟩ := (hf i).2
      have := mem_screen.mp hh i
      rw [lengths,Int.toNat_of_nonneg (by omega)] at ea
      obtain ⟨⟨b,hb',eb⟩,le⟩ := high_spec hd i
      have hu := (mem_rect.mp (hb hb') i).2
      have hl := le a ha
      simp only [Pi.sub_apply,Pi.one_apply] at hu
      simp only [sides,Pi.add_apply,Pi.one_apply]
      omega
  · rintro ⟨hd,hl,he⟩
    have hm : D ∈ masks h := masks_iff.mpr ⟨hd,hl,he⟩
    refine ⟨hd,(mem_subsets.mp (mem_filter.mp hm).1).2,?_⟩
    intro i
    obtain ⟨⟨a,ha,ea⟩,_⟩ := low_spec hd i
    obtain ⟨⟨b,hb,eb⟩,_⟩ := high_spec hd i
    have := mem_screen.mp hh i
    exact ⟨⟨a,ha,ea.trans (congrFun hl i)⟩,⟨b,hb,by
      rw [eb,lengths,Int.toNat_of_nonneg (by omega)]
      exact congrFun he i⟩⟩

theorem same_H (c : ℕ) (hc : 1 ≤ c) (hh : h ∈ screen n) :
    H (c:ℤ) (lengths h) = (Grid.H c h : ℤ) := by
  rw [H,Grid.H,Nat.cast_sum,same_masks hh]
  exact sum_congr rfl fun D _ => by rw [Nat.cast_pow,Nat.cast_sub hc,Nat.cast_one]

theorem same_G (hh : h ∈ screen n) : Gcount (lengths h) = spanningBlack h := by
  rw [Gcount,spanningBlack,same_masks hh,same_box hh,Grid.box_card]

theorem pos_lengths (hh : h ∈ screen n) (i : ι) : 0 < lengths h i :=
  Int.lt_toNat.mpr (by simpa using (mem_screen.mp hh i).1)

theorem le_lengths (hh : h ∈ screen n) : lengths h ≤ lengths n :=
  fun i => Int.toNat_le_toNat (mem_screen.mp hh i).2

noncomputable def computedH (n h : ι → ℤ) (c : ℕ) : ℕ :=
  (execute (lengths n) univ.toList (fun x => (c:ℤ)^(∏ i, x i) - 1) (lengths h)).toNat

noncomputable def computedG (n h : ι → ℤ) : ℕ :=
  (execute (lengths n) univ.toList (inputG (volume n)) (lengths h)).toNat /
    2^(volume n-volume h)

theorem computedH_eq (c : ℕ) (hc : 1 ≤ c) (hh : h ∈ screen n) :
    computedH n h c = Grid.H c h := by
  rw [computedH,execute_H _ (pos_lengths hh) (le_lengths hh),same_H _ hc hh,
    Int.toNat_natCast]

theorem computedG_eq (hh : h ∈ screen n) : computedG n h = spanningBlack h := by
  have he : execute (lengths n) univ.toList (inputG (volume n)) (lengths h) =
      2^(volume n-volume h) * (Gcount (lengths h) : ℤ) :=
    execute_G (pos_lengths hh) (le_lengths hh)
  rw [computedG,he,same_G hh,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,← Int.natCast_pow,
    ← Int.natCast_mul,Int.toNat_natCast,Nat.mul_div_cancel_left _ (by positivity)]


/-- The five counts obtained by the two integral transforms c = 2,3 and
the separately scaled transform for the spanning black supports. -/
theorem proposition11_counts (n : ι → ℤ) :
    (figures (axes ι) (screen n)).card = ∑ h ∈ screen n, computedH n h 2 ∧
    (patches n).card = ∑ h ∈ screen n, 2^volume h ∧
    (fullSearches (screen n)).card = ∑ h ∈ screen n, computedH n h 3 ∧
    (searches (screen n)).card =
      ∑ h ∈ screen n, computedH n h 3 * (2^places n h - 1) ∧
    (good (screen n)).card = ∑ h ∈ screen n, computedG n h := by
  refine ⟨?_,theorem10_patches n,?_,?_,?_⟩
  · rw [theorem10_figures]
    exact sum_congr rfl fun _ hh => (computedH_eq _ (by decide) hh).symm
  · rw [theorem10_full]
    exact sum_congr rfl fun _ hh => (computedH_eq _ (by decide) hh).symm
  · rw [theorem10_searches]
    exact sum_congr rfl fun _ hh => by rw [computedH_eq _ (by decide) hh]
  · rw [theorem10_good]
    exact sum_congr rfl fun _ hh => (computedG_eq hh).symm

end Grid.Differences

