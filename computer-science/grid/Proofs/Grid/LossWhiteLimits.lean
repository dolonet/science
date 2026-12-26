import Grid.LossWhiteCounts

/-! The Section 5 loss bound for the actual invariant white searches. -/

namespace Grid
open Finset Estimates

variable {G : Type} [LinearOrderedAddCommGroup G]

/-- The displacement tail with binary, rather than ternary, cell choices. -/
theorem displacement_half_tail (X : Finset G) (o : Anchor G) {b : ℕ}
    (hb : BoundaryBound X b) :
    (∑ z ∈ deltas X, (1/2:ℚ)^displacementLoss X z) ≤
      ((b:ℚ)^2+3*b+4)*(1/2:ℚ)^b := by
  refine finite_tail_bound (deltas X) (displacementLoss X) (x:=1/2)
    (by norm_num) (by norm_num) (max b X.card) b (le_max_left _ _) ?_ ?_
    (fun k => (k:ℚ)*(k+1)) (fun k => ((k:ℚ)^2+3*k+4)*(1/2:ℚ)^k) ?_ ?_ ?_
  · intro z hz
    exact Nat.le_sub_of_add_le (hb z (mem_deltas.mp hz).1)
  · intro z _
    exact (Nat.sub_le _ _).trans (le_max_right _ _)
  · intro k
    dsimp only
    exact_mod_cast displacement_prefix X o inferInstance (fun _ _ _ h => add_lt_add_right h _) k
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h : 0 ≤ (max b X.card:ℚ) := by positivity
    push_cast
    nlinarith only [h]
  · intro k
    dsimp only
    push_cast
    rw [pow_succ]
    ring_nf
    exact le_rfl

theorem badBlack_half_mass (X : Finset G) :
    ((badBlack X).card:ℚ)/2^X.card ≤
      ∑ z ∈ deltas X, (1/2:ℚ)^displacementLoss X z := by
  have hc : ((badBlack X).card:ℚ) ≤
      ∑ z ∈ deltas X, (((X ∩ shift X z).powerset.card:ℕ):ℚ) := by
    exact_mod_cast (show (badBlack X).card ≤
      ∑ z ∈ deltas X, (X ∩ shift X z).powerset.card from card_biUnion_le)
  apply (div_le_div_of_nonneg_right hc (by positivity)).trans
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  have hs : (X ∩ shift X z).card ≤ X.card := card_le_card (inter_subset_left ..)
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,displacementLoss,overlap,one_div_pow,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,
    Nat.add_sub_of_le hs,one_mul]

/-- The actual number h_X of invariant searches accepting the empty image
fills all but a small fraction of the 2^n binary labels. -/
theorem lossWhite_probability (X : Finset G) (o : Anchor G) :
    let b := boundary X
    0 ≤ 1-((whiteSearches X).card:ℚ)/2^X.card ∧
      1-((whiteSearches X).card:ℚ)/2^X.card ≤ ((b:ℚ)^2+3*b+4)*(1/2:ℚ)^b := by
  intro b
  have hcard : ((whiteSearches X).card:ℚ) ≤ (2:ℚ)^X.card := by
    exact_mod_cast (whiteSearches_upper X o).trans (Nat.sub_le _ _)
  have hpos : 0 < (2:ℚ)^X.card := by positivity
  have hleft : 0 ≤ 1-((whiteSearches X).card:ℚ)/2^X.card :=
    sub_nonneg.mpr ((div_le_iff hpos).mpr (by simpa only [one_mul] using hcard))
  refine ⟨hleft,?_⟩
  by_cases hn : 1 < X.card
  · have hs : badBlack X ⊆ X.powerset := fun A hA => mem_powerset.mpr (badBlack_subset hA)
    have hsum : 2^X.card ≤ (whiteSearches X).card+(badBlack X).card := by
      rw [← card_powerset,← card_sdiff_add_card_eq_card hs]
      exact Nat.add_le_add_right (whiteSearches_lower X o hn) _
    have hsum' : (2:ℚ)^X.card ≤ ((whiteSearches X).card:ℚ)+((badBlack X).card:ℚ) := by
      exact_mod_cast hsum
    have hh := div_le_div_of_nonneg_right hsum' hpos.le
    rw [div_self hpos.ne',add_div] at hh
    have hh' : 1-((whiteSearches X).card:ℚ)/2^X.card ≤ ((badBlack X).card:ℚ)/2^X.card := by
      linarith only [hh]
    exact hh'.trans ((badBlack_half_mass X).trans (displacement_half_tail X o (attained hn).1))
  · have hb : b ≤ 1 := (Nat.sub_le _ _).trans (le_of_not_gt hn)
    have hp : (0:ℚ) ≤ ((whiteSearches X).card:ℚ)/2^X.card := by positivity
    have he : b = 0 ∨ b = 1 := by omega
    rcases he with he | he <;> rw [he] <;> norm_num <;> linarith only [hp]

/-- The finite probability estimate applies to a lattice without a supplied
order or anchor. -/
theorem lossWhite_lattice_probability {d : ℕ} (X : Finset (Fin d → ℤ)) :
    let b := boundary X
    0 ≤ 1-((whiteSearches X).card:ℚ)/2^X.card ∧
      1-((whiteSearches X).card:ℚ)/2^X.card ≤ ((b:ℚ)^2+3*b+4)*(1/2:ℚ)^b := by
  letI := Isolation.lexOrder d
  exact lossWhite_probability X (axes (Fin d))

/-- If the boundary grows on a sequence of nonempty windows, h_X is
asymptotic to 2^n. The lattice dimension may vary with the index. -/
theorem lossWhite_lattice_equiv (d : ℕ → ℕ) (X : (j : ℕ) → Finset (Fin (d j) → ℤ))
    (hg : Grows (fun j => boundary (X j))) :
    Equivalent (fun j => ((whiteSearches (X j)).card:ℚ)) (fun j => (2:ℚ)^(X j).card) := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (div_pos he (by norm_num : (0:ℚ) < 65536)) (by norm_num : (9/10:ℚ) < 1)
  obtain ⟨m,hm⟩ := hg k
  refine ⟨m,fun j hj => ?_⟩
  let b := boundary (X j)
  have h₀ : (0:ℚ) ≤ b := by positivity
  have hdecay : ((b:ℚ)^2+3*b+4)*(1/2:ℚ)^b ≤ 65536*(9/10:ℚ)^b := by
    apply le_trans _ (lossWindow_polynomial_decay b)
    exact mul_le_mul (by nlinarith only [h₀]) (pow_le_pow_left (by norm_num) (by norm_num) _)
      (by positivity) (by positivity)
  have hp : (9/10:ℚ)^b ≤ (9/10:ℚ)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm j hj)
  have hlim := (lt_div_iff (by norm_num : (0:ℚ) < 65536)).mp (lt_of_le_of_lt hp hk)
  obtain ⟨h₁,h₂⟩ := lossWhite_lattice_probability (X j)
  change 1-((whiteSearches (X j)).card:ℚ)/2^(X j).card ≤
      ((b:ℚ)^2+3*b+4)*(1/2:ℚ)^b at h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,hdecay,hlim,he]

end Grid
