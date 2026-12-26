import Grid.IsolationCountsWidth
import Grid.IsolationLongWeights

/-!
# Width of powers, products and partial sums for Proposition 11
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n h : ι → ℤ}

theorem mask_subset (h : ι → ℤ) : masks h ⊆ (Grid.box h).powerset :=
  fun _ hd => mem_powerset.mpr (mem_subsets.mp (mem_filter.mp hd).1).2

theorem H3_bound (h : ι → ℤ) : Grid.H 3 h ≤ 3^volume h := by
  have he := sum_pow_mul_eq_add_pow 2 1 (Grid.box h)
  simp only [one_pow,mul_one,Grid.box_card,show (2:ℕ)+1=3 from rfl] at he
  rw [← he]
  exact sum_le_sum_of_subset (mask_subset h)

theorem G_bound (h : ι → ℤ) : spanningBlack h ≤ 3^volume h := by
  have he := sum_pow_mul_eq_add_pow 1 2 (Grid.box h)
  simp only [one_pow,one_mul,Grid.box_card,show (1:ℕ)+2=3 from rfl] at he
  rw [← he]
  exact sum_le_sum_of_subset (mask_subset h)

theorem powers_bound (hh : h ∈ screen n) :
    2^volume h ≤ 2^volume n ∧ 3^volume h ≤ 2^(2*volume n) ∧
    2^places n h ≤ 2^volume n ∧ 3^places n h ≤ 2^(2*volume n) := by
  have a := Longitudinal.volume_le hh
  have b : places n h ≤ volume n := Longitudinal.volume_le (Longitudinal.dual_mem hh)
  have f : ∀ m ≤ volume n, 3^m ≤ 2^(2*volume n) := by
    intro m hm
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) hm).trans (Nat.pow_le_pow_left (by decide) _)
  exact ⟨Nat.pow_le_pow_right (by decide) a,f _ a,Nat.pow_le_pow_right (by decide) b,f _ b⟩

/-- Each final summand in the five primal formulas is bounded separately. -/
theorem terms_bound (hh : h ∈ screen n) :
    let B := 2^(3*volume n)
    Grid.H 2 h ≤ B ∧ 2^volume h ≤ B ∧ Grid.H 3 h ≤ B ∧
    Grid.H 3 h * (2^places n h - 1) ≤ B ∧ spanningBlack h ≤ B := by
  obtain ⟨a,b,c,_⟩ := powers_bound hh
  have x : 2^volume n ≤ 2^(3*volume n) := Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(2*volume n) ≤ 2^(3*volume n) := Nat.pow_le_pow_right (by decide) (by omega)
  have z : 2^(2*volume n)*2^volume n = 2^(3*volume n) := by
    rw [← pow_add]; congr 1; omega
  have hc := (H3_bound h).trans b
  exact ⟨(Longitudinal.H2_bound h).trans (a.trans x),a.trans x,hc.trans y,
    (Nat.mul_le_mul hc ((Nat.sub_le _ _).trans c)).trans_eq z,(G_bound h).trans (b.trans y)⟩

/-- Bound every accumulator after any subset of the input shapes. -/
theorem sum_bound {s : Finset (ι → ℤ)} (hs : s ⊆ screen n)
    (w : (ι → ℤ) → ℕ) (hw : ∀ h ∈ screen n, w h ≤ 2^(3*volume n)) :
    ∑ h ∈ s, w h ≤ 2^(4*volume n) := by
  have hc := card_le_card hs
  rw [screen_card] at hc
  calc
    _ ≤ s.card * 2^(3*volume n) := by
      simpa only [smul_eq_mul] using sum_le_card_nsmul s w _ (fun h hh => hw h (hs hh))
    _ ≤ 2^volume n * 2^(3*volume n) :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.lt_two_pow _).le)
    _ = _ := by rw [← pow_add];congr 1;omega

theorem five_accumulators {s : Finset (ι → ℤ)} (hs : s ⊆ screen n) :
    let B := 2^(4*volume n)
    (∑ h ∈ s, Grid.H 2 h) ≤ B ∧ (∑ h ∈ s, 2^volume h) ≤ B ∧
    (∑ h ∈ s, Grid.H 3 h) ≤ B ∧
    (∑ h ∈ s, Grid.H 3 h * (2^places n h - 1)) ≤ B ∧
    (∑ h ∈ s, spanningBlack h) ≤ B :=
  ⟨sum_bound hs _ (fun _ hh => (terms_bound hh).1),
   sum_bound hs _ (fun _ hh => (terms_bound hh).2.1),
   sum_bound hs _ (fun _ hh => (terms_bound hh).2.2.1),
   sum_bound hs _ (fun _ hh => (terms_bound hh).2.2.2.1),
   sum_bound hs _ (fun _ hh => (terms_bound hh).2.2.2.2)⟩

end Grid.Differences

