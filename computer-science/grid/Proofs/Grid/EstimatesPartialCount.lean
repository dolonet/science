import Grid.EstimatesDeletion

/-! # Appendix C.3. Exact decomposition of partial searches by box -/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ}

def partialTerm (n h : ι → ℤ) : ℚ :=
  (H 3 h : ℚ)*(2^places n h - 2)/3^volume n

def other (n : ι → ℤ) := screen n \
  (univ.filter (fun i => 1 < n i)).image (shorten n)

def single (n : ι → ℤ) (i : ι) : ℚ :=
  if 1 < n i then (H 3 (shorten n i) : ℚ)/3^volume n else 0

def recoverBox (n : ι → ℤ) (k : ι → ℕ) := fun i => n i - (k i:ℤ)

def tail (n : ι → ℤ) (k : ι → ℕ) : ℚ :=
  if recoverBox n k ∈ other n then partialTerm n (recoverBox n k) else 0

theorem term_sum (n : ι → ℤ) :
    (searches (screen n)).card / (3:ℚ)^volume n -
    (fullSearches (screen n)).card / (3:ℚ)^volume n =
      ∑ h ∈ screen n, partialTerm n h := by
  rw [theorem10_searches,theorem10_full,Nat.cast_sum,Nat.cast_sum,sum_div,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  have hp : 1 ≤ (2:ℕ)^places n h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  unfold partialTerm
  ring

theorem partialTerm_full (n : ι → ℤ) : partialTerm n n = 0 := by
  have he : places n n = 1 := by simp [places,volume]
  simp [partialTerm,he]

theorem recover_deficits (hh : h ∈ screen n) : recoverBox n (deficits n h) = h := by
  funext i
  simp only [recoverBox,deficits,Int.toNat_sub_of_le (mem_screen.mp hh i).2,sub_sub_cancel]

theorem deficits_recover (n : ι → ℤ) (k : ι → ℕ) : deficits n (recoverBox n k) = k := by
  funext i
  simp [recoverBox,deficits]

theorem deficits_range (l : ι) (hl : ∀ i, n i ≤ n l) (hh : h ∈ screen n) :
    deficits n h ∈ Fintype.piFinset (fun _ => range (n l).toNat) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range]
  apply Int.lt_toNat.mpr
  unfold deficits
  rw [Int.toNat_sub_of_le (mem_screen.mp hh i).2]
  have := hl i
  have := (mem_screen.mp hh i).1
  omega

theorem partial_tail_sum (l : ι) (hl : ∀ i, n i ≤ n l) :
    (∑ h ∈ other n, partialTerm n h) =
      ∑ k ∈ Fintype.piFinset (fun _ => range (n l).toNat), tail n k := by
  unfold tail
  rw [← sum_filter]
  apply sum_bij' (fun h _ => deficits n h) (fun k _ => recoverBox n k)
  · intro h hh
    have hu := (mem_sdiff.mp hh).1
    exact mem_filter.mpr ⟨deficits_range l hl hu,by rwa [recover_deficits hu]⟩
  · intro k hk
    exact (mem_filter.mp hk).2
  · intro h hh
    exact recover_deficits (mem_sdiff.mp hh).1
  · intro k _
    exact deficits_recover n k
  · intro h hh
    rw [recover_deficits (mem_sdiff.mp hh).1]

theorem partialCount (hn : ∀ i, 1 ≤ n i) (l : ι) (hl : ∀ i, n i ≤ n l) :
    (searches (screen n)).card / (3:ℚ)^volume n -
    (fullSearches (screen n)).card / (3:ℚ)^volume n =
      2*(∑ i, single n i) + ∑ k ∈ Fintype.piFinset (fun _ => range (n l).toNat), tail n k := by
  let s := univ.filter (fun i => 1 < n i)
  have he : s.image (shorten n) ⊆ screen n := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact (shorten_mem hn i).mpr (mem_filter.mp hi).2
  rw [term_sum,← sum_sdiff (f:=partialTerm n) he,← partial_tail_sum l hl,add_comm]
  congr 1
  rw [sum_image (fun _ _ _ _ h => shorten_injective n h)]
  unfold single
  rw [← sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [partialTerm,shorten_places]
  ring

end Grid.Estimates
