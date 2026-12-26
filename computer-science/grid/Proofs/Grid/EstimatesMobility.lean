import Grid.EstimatesSampleCounts
import Grid.EstimatesConsequences

/-! # Appendix C.2. The probability of accepting a movable support -/

namespace Grid.Estimates
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

theorem white_test (hx : 1 < X.card) {x : G} (h : x ∈ X) :
    table X ∅ {x} {0} ∈ sample X := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hx
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ X, x ≠ y := by
    by_cases h : x = a
    · exact ⟨b,hb,h.symm ▸ hne⟩
    exact ⟨a,ha,h⟩
  have v : Valid X ∅ {x} {0} := ⟨by simp,by simp,by simp,by simp [h]⟩
  exact mem_sample.mpr ⟨⟨_,_,_,v,rfl⟩,{y},
    mem_table.mpr ⟨singleton_subset_iff.mpr hy,0,mem_singleton_self _,by simp [Matches,hxy,hxy.symm]⟩,
    singleton_nonempty _,by rwa [fits_one,shift_card]⟩

theorem sample_size (hx : 1 < X.card) : X.card ≤ (sample X).card := by
  let f := fun x => table X ∅ {x} {0}
  have hs : X.image f ⊆ sample X := by
    intro g hg
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hg
    exact white_test hx hx'
  have he : Set.InjOn f ↑X := by
    intro x hx y _ hxy
    by_contra hn
    have hu : {x} ∈ f y := mem_table.mpr ⟨singleton_subset_iff.mpr hx,
      0,mem_singleton_self _,by simp [Matches,hn,Ne.symm hn]⟩
    rw [← hxy] at hu
    obtain ⟨_,v,hv,_,hw⟩ := mem_table.mp hu
    simp [mem_singleton.mp hv] at hw
  have hb := card_le_card hs
  rwa [card_image_of_injOn he] at hb

theorem sample_fraction (o : Anchor G) (hx : 1 < X.card)
    {t : ℕ} (ht : BoundaryBound X t) :
    ((sample X ∩ good X).card:ℚ)/(sample X).card < (1/2:ℚ)^t := by
  have hs : 0 < (sample X).card := lt_of_lt_of_le (by omega) (sample_size hx)
  have he := theorem8 o hx ht
  have hu : 2^t * (sample X ∩ good X).card < (sample X).card := by
    have hh : (2:ℕ)^t ≤ 1+2^(t+1) := (Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans (Nat.le_add_left _ _)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) he
  rw [div_pow,one_pow,div_lt_div_iff (by exact_mod_cast hs) (by positivity),one_mul,mul_comm]
  exact_mod_cast hu

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

theorem volume_large (hn : ∀ i, 1 ≤ n i) (l : ι) :
    area n l ≤ volume n := by
  rw [← area_volume n l]
  exact Nat.le_mul_of_pos_left _ (toNat_pos (hn l))

theorem sample_eq (hn : ∀ i, 1 ≤ n i) (hx : 1 < volume n) :
    (searches (screen n)).card + (sample (screen n) ∩ good (screen n)).card =
    (good (screen n)).card + (sample (screen n)).card + 1 := by
  have := sample_numerator (n:=n) hn
  have := sample_denominator (n:=n) hn hx
  omega

theorem sample_error (hn : ∀ i, 1 ≤ n i) (hx : 1 < volume n) :
    let X := screen n
    |(((searches X).card:ℚ) - (good X).card) / (sample X).card - 1| ≤
      ((sample X ∩ good X).card:ℚ)/(sample X).card + 1/(sample X).card := by
  let X := screen n
  have hs : 0 < ((sample X).card:ℚ) := by
    have hv : 1 < X.card := by dsimp only [X]; rwa [screen_card]
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < X.card) (sample_size hv)
  have hu : ((searches X).card:ℚ) + (sample X ∩ good X).card =
      (good X).card + (sample X).card + 1 := by exact_mod_cast sample_eq hn hx
  change |(((searches X).card:ℚ) - (good X).card) / (sample X).card - 1| ≤ _
  rw [div_sub_one hs.ne',abs_div,abs_of_pos hs,← add_div,div_le_div_right hs,abs_le]
  constructor <;> linarith only [hu,Nat.cast_nonneg (α:=ℚ) (sample X ∩ good X).card]

theorem search_pos (hx : 0 < X.card) : 0 < ((searches X).card:ℚ) := by
  have he := singleton_search (card_pos.mp hx) (empty_subset _)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_searches.mpr he⟩)

section
variable {d : ℕ → ℕ} (a : ∀ k, Fin (d k) → ℤ) (l : ∀ k, Fin (d k))
    (hn : ∀ k i, 1 ≤ a k i) (hl : ∀ k i, a k i ≤ a k (l k))
    (ht : ∀ M : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, M ≤ area (a k) (l k))

theorem conditional_limit :
    Converges (fun k => ((sample (screen (a k)) ∩ good (screen (a k))).card:ℚ) /
      (sample (screen (a k))).card) 0 := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℚ) < 1)
  obtain ⟨k₀,h₀⟩ := ht (max m 2)
  refine ⟨k₀,fun k hk => ?_⟩
  have ha := h₀ k hk
  have hv := volume_large (n:=a k) (hn k) (l k)
  have hx : 1 < (screen (a k)).card := by rw [screen_card]; omega
  rw [sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_lt_of_le (sample_fraction (axes _) hx (boundary_rectangle (n:=a k)
    (i:=l k) (hn k) (hl k)))
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : m ≤ area (a k) (l k))).trans hm.le)

theorem failure_per_movable :
    Converges (fun k => (((searches (screen (a k))).card:ℚ) -
      (good (screen (a k))).card) / (sample (screen (a k))).card) 1 := by
  intro ε hε
  have hp : 0 < ε/2 := by linarith
  obtain ⟨m,hm⟩ := conditional_limit a l hn hl ht (ε/2) hp
  obtain ⟨u,hu⟩ := exists_nat_gt (1/(ε/2))
  obtain ⟨k₀,h₀⟩ := ht (max u 2)
  refine ⟨max m k₀,fun k hk => ?_⟩
  have ha := h₀ k (by omega)
  have hv := volume_large (n:=a k) (hn k) (l k)
  have hx : 1 < (screen (a k)).card := by rw [screen_card]; omega
  have hs := sample_size hx
  rw [screen_card] at hs
  have hb : 1 / ((sample (screen (a k))).card:ℚ) < ε/2 := by
    rw [one_div_lt (by exact_mod_cast (show 0 < (sample (screen (a k))).card by omega)) hp]
    exact hu.trans_le (by exact_mod_cast (show u ≤ (sample (screen (a k))).card by omega))
  apply lt_of_le_of_lt (sample_error (n:=a k) (hn k) (by omega))
  specialize hm k (by omega)
  dsimp only at hm
  rw [sub_zero] at hm
  linarith only [(abs_lt.mp hm).2,hb]

theorem movable_equivalent :
    Equivalent (fun k => ((sample (screen (a k))).card:ℚ)/(searches (screen (a k))).card)
      (fun k => 1-((good (screen (a k))).card:ℚ)/(searches (screen (a k))).card) := by
  have hc : Converges (fun _ => (1:ℚ)) 1 := by
    intro ε hε
    exact ⟨0,fun _ _ => by simpa using hε⟩
  have hh := quotient_limit hc (failure_per_movable a l hn hl ht)
  intro ε hε
  obtain ⟨m,hm⟩ := hh ε hε
  refine ⟨m,fun k hk => ?_⟩
  have hx : 0 < (screen (a k)).card := card_pos.mpr
    ⟨a k,mem_screen.mpr fun i => ⟨hn k i,le_rfl⟩⟩
  have hp := (search_pos hx).ne'
  dsimp only
  rw [one_sub_div hp,div_div_div_cancel_right _ hp]
  specialize hm k hk
  dsimp only at hm
  rwa [one_div_div] at hm

theorem movable_limit :
    Converges (fun k => ((sample (screen (a k))).card:ℚ)/(searches (screen (a k))).card) 0 := by
  intro ε hε
  obtain ⟨m,hm⟩ := movable_equivalent a l hn hl ht 1 (by norm_num)
  obtain ⟨u,hu⟩ := representable_limit a l hn hl ht (ε/2) (by linarith)
  refine ⟨max m u,fun k hk => ?_⟩
  specialize hm k (by omega)
  specialize hu k (by omega)
  dsimp only at hm hu
  let X := screen (a k)
  let r := ((searches X).card:ℚ)
  let s := ((sample X).card:ℚ)
  let g := ((good X).card:ℚ)
  change |s/r/(1-g/r)-1| < 1 at hm
  change |g/r-1| < ε/2 at hu
  change |s/r-0| < ε
  have hp : 1-g/r ≠ 0 := by intro hf; simp [hf] at hm
  have he : |s/r/(1-g/r)| < 2 := by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hm]
  rw [sub_zero,← div_mul_cancel₀ (s/r) hp,abs_mul,abs_sub_comm 1]
  nlinarith only [mul_lt_mul' he.le hu (abs_nonneg _) (by norm_num : (0:ℚ) < 2)]

end
end Grid.Estimates
