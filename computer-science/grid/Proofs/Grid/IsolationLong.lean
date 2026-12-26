import Grid.Enumeration
import Grid.Boundary
import Grid.EstimatesUniform

/-!
# Appendix C.1. Longitudinal contributions

The shape h in the search sum is the rectangle of admissible masks for
a normalized set of shifts with exact side lengths n - h + 1. Keeping all
transverse lengths of h amounts to allowing shifts along just one axis.
-/

namespace Grid.Longitudinal
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ} {i : ι}

theorem same_area (hh : h ∈ screen n) :
    area h i = area n i ↔ ∀ k, k ≠ i → h k = n k := by
  constructor
  · intro eq k hk
    by_contra ne
    have contra : area h i < area n i := by
      apply prod_lt_prod
      · intro j _
        have := (mem_screen.mp hh j).1
        exact Int.lt_toNat.mpr (by omega)
      · intro j _
        exact Int.toNat_le_toNat (mem_screen.mp hh j).2
      · refine ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩,?_⟩
        have := mem_screen.mp hh k
        rw [Int.lt_toNat,Int.toNat_of_nonneg (by omega)]; omega
    exact contra.ne eq
  · intro e
    exact prod_congr rfl fun k hk => congrArg Int.toNat (e k (mem_erase.mp hk).1)

/-- The slice indexed by the diameter of a shift set. -/
def slice (n : ι → ℤ) (i : ι) (j : ℕ) : ι → ℤ :=
  fun k => if k = i then n k - j else n k

theorem slice_mem (hn : ∀ k, 1 ≤ n k) (hj : j ∈ range (n i).toNat) :
    slice n i j ∈ screen n := by
  rw [mem_screen]
  intro k
  by_cases hk : k = i
  · rw [hk,slice,if_pos rfl]
    rw [mem_range,Int.lt_toNat] at hj
    omega
  · simp [slice,hk,hn k]

theorem slice_area (n : ι → ℤ) (i : ι) (j : ℕ) :
    area (slice n i j) i = area n i := by
  apply prod_congr rfl
  intro k hk
  simp [slice,(mem_erase.mp hk).1]

theorem slice_volume (n : ι → ℤ) (i : ι) (j : ℕ) :
    volume (slice n i j) = ((n i).toNat - j) * area n i := by
  rw [← area_volume _ i,slice_area,slice,if_pos rfl]
  congr 1
  by_cases hp : 0 ≤ n i
  · exact (congrArg (fun x : ℤ => (x - (j:ℤ)).toNat) (Int.toNat_of_nonneg hp).symm).trans (Int.toNat_sub ..)
  · rw [Int.toNat_of_nonpos (by omega),Int.toNat_of_nonpos (by omega),Nat.zero_sub]

theorem sum_slices {R : Type} [AddCommMonoid R] (hn : ∀ k, 1 ≤ n k)
    (i : ι) (f : (ι → ℤ) → R) :
    ∑ h ∈ (screen n).filter (fun h => area h i = area n i), f h =
      ∑ j ∈ range (n i).toNat, f (slice n i j) := by
  symm
  apply sum_bij (fun j _ => slice n i j)
  · exact fun j hj => mem_filter.mpr ⟨slice_mem hn hj,slice_area ..⟩
  · intro a _ b _ eq
    have := congrFun eq i
    simp [slice] at this
    exact this
  · intro h hh
    obtain ⟨hs,he⟩ := mem_filter.mp hh
    have hi := mem_screen.mp hs i
    refine ⟨(n i - h i).toNat,mem_range.mpr (by rw [Int.lt_toNat,Int.toNat_of_nonneg (by omega)]; omega),?_⟩
    funext k
    by_cases hk : k = i
    · rw [hk,slice,if_pos rfl,Int.toNat_of_nonneg (by omega)]; omega
    · rw [slice,if_neg hk,(same_area hs).mp he k hk]
  · exact fun _ _ => rfl

theorem dual_slice (n : ι → ℤ) (i : ι) (j : ℕ) :
    n - slice n i j + 1 = fun k => if k = i then (j:ℤ)+1 else 1 := by
  funext k
  by_cases hk : k = i <;> simp [slice,hk]

def rod (i : ι) (j : ℕ) : ι → ℤ := fun k => if k = i then (j:ℤ)+1 else 1

theorem rod_volume (i : ι) (j : ℕ) : volume (rod i j) = j+1 := by
  have ha : area (rod i j) i = 1 := by
    apply prod_eq_one
    intro k hk
    simp [rod,(mem_erase.mp hk).1]
  rw [← area_volume _ i,ha,mul_one,rod,if_pos rfl]
  apply Int.ofNat_inj.mp; rw [Int.toNat_of_nonneg (by omega)]; omega

theorem rod_fixed (hh : x ∈ box (rod i j)) (k : ι) (hk : k ≠ i) : x k = 0 := by
  have := mem_rect.mp hh k
  simp [rod,hk] at this
  omega


/-- A mask on a one-dimensional rod spans it iff it contains the two ends.
At diameter zero the two ends coincide. -/
theorem rod_mask {D : Finset (ι → ℤ)} {j : ℕ} :
    D ∈ masks (rod i j) ↔ D ⊆ box (rod i j) ∧ {0,rod i j-1} ⊆ D := by
  constructor
  · intro hm
    have hs := (mem_subsets.mp (mem_filter.mp hm).1).2
    obtain ⟨hne,hl,hv⟩ := masks_iff.mp hm
    have hhi : high D = rod i j-1 := eq_sub_of_add_eq hv
    obtain ⟨⟨a,ha,ea⟩,_⟩ := low_spec hne i
    obtain ⟨⟨b,hb,eb⟩,_⟩ := high_spec hne i
    have ea' : a = 0 := by
      funext k
      by_cases hk : k = i
      · rw [hk,ea,hl]
      exact rod_fixed (hs ha) _ hk
    have eb' : b = rod i j - 1 := by
      funext k
      by_cases hk : k = i
      · rw [hk,eb,hhi]
      rw [rod_fixed (hs hb) _ hk]
      simp [rod,hk]
    rw [ea'] at ha
    rw [eb'] at hb
    exact ⟨hs,insert_subset ha (singleton_subset_iff.mpr hb)⟩
  · rintro ⟨hs,hends⟩
    have ha : 0 ∈ D := hends (by simp)
    have hb : rod i j-1 ∈ D := hends (by simp)
    have ne : D.Nonempty := ⟨0,ha⟩
    rw [masks_iff]
    refine ⟨ne,?_,?_⟩
    · funext k
      obtain ⟨⟨a,h,e⟩,le⟩ := low_spec ne k
      exact le_antisymm (le _ ha) (e ▸ (mem_rect.mp (hs h) k).1)
    · have eq : high D = rod i j - 1 := by
        funext k
        obtain ⟨⟨b,h,e⟩,le⟩ := high_spec ne k
        exact le_antisymm (e ▸ (mem_rect.mp (hs h) k).2) (le _ hb)
      rw [sides,eq,sub_add_cancel]

theorem ends_subset (i : ι) (j : ℕ) : {0,rod i j - 1} ⊆ box (rod i j) := by
  have hh : rod i j ∈ screen (rod i j) := by
    refine mem_screen.mpr fun k => ⟨?_,le_rfl⟩
    unfold rod
    split <;> omega
  exact (rod_mask.mp (box_mem hh)).2

theorem ends_card (i : ι) (j : ℕ) :
    ({0,rod i j - 1} : Finset (ι → ℤ)).card = if j = 0 then 1 else 2 := by
  by_cases hj : j = 0
  · have eq : rod i j = 1 := by funext k; simp [rod,hj]
    rw [eq]; simp [hj]
  have ne : (0 : ι → ℤ) ≠ rod i j - 1 := by
    intro eq
    have := congrFun eq i
    simp [rod] at this
    omega
  simp [ne,hj]


theorem rod_sum (i : ι) (j : ℕ) (f : ℕ → ℕ) :
    ∑ D ∈ masks (rod i j), f D.card =
    ∑ D ∈ (box (rod i j) \ {0,rod i j - 1}).powerset,
      f ((if j = 0 then 1 else 2) + D.card) := by
  let E : Finset (ι → ℤ) := {0,rod i j - 1}
  have sub := ends_subset i j
  have inv : ∀ D ∈ (box (rod i j) \ E).powerset, (E ∪ D) \ E = D := by
    intro D hd
    ext x
    have hne : x ∈ D → x ∉ E :=
      fun h => (mem_sdiff.mp ((mem_powerset.mp hd) h)).2
    by_cases h : x ∈ E
    · simp [h,show x ∉ D from fun hx => hne hx h]
    · simp [h]
  symm
  apply sum_bij (fun D _ => E ∪ D)
  · intro D hd
    exact rod_mask.mpr ⟨union_subset sub ((mem_powerset.mp hd).trans (sdiff_subset ..)),
      subset_union_left ..⟩
  · intro D hd V hv eq
    exact (inv D hd).symm.trans ((congrArg (· \ E) eq).trans (inv V hv))
  · intro D hd
    obtain ⟨hs,he⟩ := rod_mask.mp hd
    refine ⟨D \ E,mem_powerset.mpr ?_,?_⟩
    · exact fun _ hx => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · ext x
      by_cases h : x ∈ E
      · simp [h,he h]
      · simp [h]
  · intro D hd
    have dis : Disjoint E D := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (mem_powerset.mp hd hy)).2 hx
    rw [card_union_of_disjoint dis,show E.card = _ from ends_card i j]

/-- Row formula from Section 5.2, including singleton rows. -/
theorem H_rod (i : ι) (j c : ℕ) (hc : 1 ≤ c) :
    H c (rod i j) = if j = 0 then c-1 else (c-1)^2 * c^(j-1) := by
  let E : Finset (ι → ℤ) := {0,rod i j - 1}
  let Z := box (rod i j) \ E
  have hs := sum_pow_mul_eq_add_pow (c-1) 1 Z
  simp only [one_pow,mul_one,Nat.sub_add_cancel hc] at hs
  have hz : Z.card = j+1 - (if j = 0 then 1 else 2) := by
    dsimp only [Z,E]
    rw [card_sdiff (ends_subset i j),box_card,rod_volume,ends_card]
  rw [H,rod_sum i j (fun k => (c-1)^k)]
  simp only [pow_add]
  rw [← mul_sum,hs,hz]
  by_cases hj : j = 0
  · simp [hj]
  rw [if_neg hj,if_neg hj,show j + 1 - 2 = j-1 by omega]

theorem H_endpoints (i : ι) (j : ℕ) : (H 2 (rod i j) : ℚ) = endpoints j := by
  rw [H_rod i j 2 (by decide)]
  cases j <;> simp [endpoints]

end Grid.Longitudinal
