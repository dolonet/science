import Grid.LossWindowLimits

/-! Uniform comparison of the two failure probabilities. -/

namespace Grid
open Finset White Estimates

section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- For each choice of a black cell all 2^(n-1) white/free labellings fail
the dictionary criterion at a single allowed position. -/
theorem lossWindow_single_black_lower (X : Finset G) (o : Anchor G)
    (hn : 1 < X.card) :
    X.card*2^(X.card-1) ≤ (searches X \ good X).card := by
  let P := X.image (fun x => ({x} : Finset G))
  have hs : P ⊆ badBlack X := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨y,hy,hne⟩ := exists_ne_of_one_lt_card hn x
    have hh : x ∈ X ∩ shift X (x-y) := mem_inter.mpr
      ⟨hx,mem_shift.mpr (by simpa using hy)⟩
    exact mem_badBlack.mpr ⟨x-y,mem_deltas.mpr ⟨sub_ne_zero.mpr hne.symm,x,hh⟩,
      singleton_subset_iff.mpr hh⟩
  have hfree : (∅ : Finset G) ∈ badBlack X := by
    obtain ⟨z,hz,_⟩ := boundary_attaining o hn
    exact mem_badBlack.mpr ⟨z,hz,empty_subset _⟩
  have hnot : (∅ : Finset G) ∉ P := by simp [P]
  have hsub : insert ∅ P ⊆ badBlack X := insert_subset_iff.mpr ⟨hfree,hs⟩
  have hsum : (∑ A ∈ P, 2^(X.card-A.card)) = X.card*2^(X.card-1) := by
    dsimp only [P]
    rw [sum_image (by intro a _ b _ he; simpa using he)]
    simp [sum_const,nsmul_eq_mul]
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun A => 2^(X.card-A.card)) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hnot,hsum,← single_failure_count o hn] at hle
  have hc : X.card*2^(X.card-1) ≤ (byStart X (o.norm {0}) \ good X).card := by
    have hpos : 0 < (2:ℕ)^X.card := by positivity
    simp only [card_empty,Nat.sub_zero] at hle
    omega
  apply hc.trans
  apply card_le_card
  intro f hf
  obtain ⟨hC,hD⟩ := mem_sdiff.mp hf
  obtain ⟨A,B,h,hf'⟩ := (mem_single_start o (card_pos.mp (by omega))).mp hC
  exact mem_sdiff.mpr ⟨mem_searches.mpr ⟨A,B,{0},h,hf'⟩,hD⟩

end

section
variable {G : Type} [LinearOrderedAddCommGroup G]

/-- At most one translation-invariant search accepting the empty image can
occur in each start-shape class. -/
theorem lossWindow_stable_excess (X : Finset G) (o : Anchor G) :
    (stablePart X (searches X)).card ≤ (good X).card+(2^X.card-1) := by
  let S := searches X
  have hsel : selected X (fun _ => True) = S := by
    rw [selected_union o,filter_true_of_mem (fun _ _ => trivial)]
    exact (start_union o X).symm
  have hi : S ∩ good X = good X := inter_eq_right.mpr (fun f hf =>
    mem_searches.mpr (mem_good.mp hf).1)
  have he := partition_count o X (fun _ => True)
  dsimp only at he
  rw [hsel,hi,filter_true_of_mem (fun _ _ => trivial)] at he
  rw [he]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ T ∈ shapes o X, (White.gap X T).card := card_biUnion_le
    _ ≤ ∑ _T ∈ shapes o X, 1 := sum_le_sum (fun _ hT => gap_le_one hT)
    _ = (shapes o X).card := by simp
    _ ≤ _ := by
      rw [← card_subsets]
      exact card_image_le

/-- The relative difference between the two failure probabilities is at most
2/n, uniformly over windows of size n. -/
theorem lossWindow_relative_failure (X : Finset G) (o : Anchor G)
    (hn : 1 < X.card) :
    let s := ((searches X).card:ℚ)
    let p := 1-((good X).card:ℚ)/s
    let i := 1-((stablePart X (searches X)).card:ℚ)/s
    0 ≤ 1-i/p ∧ 1-i/p ≤ 2/(X.card:ℚ) := by
  intro s p i
  let G₀ := ((good X).card:ℚ)
  let I₀ := ((stablePart X (searches X)).card:ℚ)
  have hS : 0 < s := by
    dsimp only [s]
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) (lossWindow_searches_lower X o hn)
  have hg : good X ⊆ searches X := fun f hf => mem_searches.mpr (mem_good.mp hf).1
  have hcard : ((X.card:ℚ)*2^(X.card-1)) ≤ ((searches X \ good X).card:ℚ) := by
    exact_mod_cast lossWindow_single_black_lower X o hn
  rw [card_sdiff hg,Nat.cast_sub (card_le_card hg)] at hcard
  change _ ≤ s-G₀ at hcard
  have hn' : 0 < (X.card:ℚ) := by exact_mod_cast (show 0 < X.card by omega)
  have hp : 0 < s-G₀ := lt_of_lt_of_le (by positivity) hcard
  have hi' : G₀ ≤ I₀ := by
    dsimp only [G₀,I₀]
    exact_mod_cast card_le_card (good_subset_stablePart X)
  have hI : I₀ ≤ G₀+(2:ℚ)^X.card := by
    have h := (lossWindow_stable_excess X o).trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
    change ((stablePart X (searches X)).card:ℚ) ≤ ((good X).card:ℚ)+(2:ℚ)^X.card
    exact_mod_cast h
  have he : 1-i/p = (I₀-G₀)/(s-G₀) := by
    change 1-(1-I₀/s)/(1-G₀/s) = _
    have hIeq : 1-I₀/s = (s-I₀)/s := by rw [sub_div,div_self hS.ne']
    have hGeq : 1-G₀/s = (s-G₀)/s := by rw [sub_div,div_self hS.ne']
    rw [hIeq,hGeq,div_div_div_cancel_right _ hS.ne',sub_div' _ _ _ hp.ne']
    congr 1
    ring
  rw [he]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hi') hp.le
  · calc
      _ ≤ (2:ℚ)^X.card/(s-G₀) := div_le_div_of_nonneg_right (by linarith only [hI]) hp.le
      _ ≤ (2:ℚ)^X.card/((X.card:ℚ)*2^(X.card-1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcard
      _ = _ := by
        have h : X.card = (X.card-1)+1 := by omega
        rw [show (2:ℚ)^X.card = (2:ℚ)^(X.card-1)*2 from by conv_lhs => rw [h,pow_succ]]
        field_simp [hn'.ne']
        ring

end

/-- On any lattice sequence with increasing cardinality, the two failure
probabilities are asymptotic. The bound is uniform in the window and dimension. -/
theorem lossWindow_lattice_relative_limit (d : ℕ → ℕ)
    (X : (j : ℕ) → Finset (Fin (d j) → ℤ))
    (hn : ∀ j, 1 < (X j).card) (hg : Grows (fun j => (X j).card)) :
    let s := fun j => ((searches (X j)).card:ℚ)
    let p := fun j => 1-((good (X j)).card:ℚ)/s j
    let i := fun j => 1-((stablePart (X j) (searches (X j))).card:ℚ)/s j
    Equivalent i p := by
  intro s p i ε he
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℚ)/ε)
  obtain ⟨m,hm⟩ := hg k
  refine ⟨m,fun j hj => ?_⟩
  letI := Isolation.lexOrder (d j)
  have hr := lossWindow_relative_failure (X j) (axes (Fin (d j))) (hn j)
  have hcard : (k:ℚ) ≤ (X j).card := by exact_mod_cast hm j hj
  have ht := (div_lt_iff he).mp (lt_of_lt_of_le hk hcard)
  have hp : (0:ℚ) < (X j).card := by exact_mod_cast (lt_trans (by decide : 0 < (1:ℕ)) (hn j))
  have hsmall : (2:ℚ)/(X j).card < ε := (div_lt_iff hp).mpr (by simpa [mul_comm] using ht)
  change 0 ≤ 1-i j/p j ∧ 1-i j/p j ≤ (2:ℚ)/(X j).card at hr
  rw [abs_lt]
  constructor <;> linarith only [hr.1,hr.2,hsmall,he]

end Grid
