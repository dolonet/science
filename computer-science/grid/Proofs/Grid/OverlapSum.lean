import Grid.OverlapBound

/-! A finite telescoping version of geometric averaging. The extra term
at zero accounts for the two different counting estimates. -/
namespace Grid.OverlapBound
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]

def multiplicity (b : ℕ) (j : ℕ) : ℚ :=
  (b+(j:ℚ))*(2*(j+1) + if j = 0 then 2 else 0)

def budget (b j : ℕ) : ℚ :=
  ((b+(j:ℚ))*(2*j+6)+4*j+24+(if j = 0 then (2:ℚ)*b/3 else 0)) * (2/3:ℚ)^j

theorem budget_step (b j : ℕ) :
    budget b (j+1) + multiplicity b j*((1-(2/3:ℚ))*(2/3:ℚ)^j) = budget b j := by
  unfold budget multiplicity
  rw [if_neg (Nat.succ_ne_zero j),pow_succ]
  push_cast
  by_cases hj : j = 0
  · subst j; norm_num; ring
  · simp only [if_neg hj]; ring

theorem budget_end (b j : ℕ) : multiplicity b j * (2/3:ℚ)^j ≤ budget b j := by
  unfold budget multiplicity
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases hj : j = 0
  · subst j; norm_num; linarith [(show (0:ℚ) ≤ b by positivity)]
  · simp only [if_neg hj]
    linarith [(show (0:ℚ) ≤ b by positivity),(show (0:ℚ) ≤ j by positivity)]

theorem shift_prefix (X : Finset G) {b r : ℕ} (hb : 0 < b) (hr : 0 < r)
    (hn : b+r = X.card) (j : ℕ) :
    (((deltas X).filter (fun z => displacementLoss X z - b ≤ j)).card:ℚ) ≤
      (X.card:ℚ)/r*multiplicity b j := by
  let D := (deltas X).filter (fun z => displacementLoss X z - b ≤ j)
  have he := popular_scaled X hb hn j D (filter_subset _ _) (fun z hz => by
    have := (mem_filter.mp hz).2
    omega)
  rw [div_mul_eq_mul_div, le_div_iff (by exact_mod_cast hr : (0:ℚ) < r)]
  unfold multiplicity
  rw [← mul_assoc]
  split <;> (rename_i hj; simp only [D, hj, ↓reduceIte] at he ⊢; exact_mod_cast he)

theorem weighted (X : Finset G) {b r : ℕ} (hb : 0 < b) (hr : 0 < r)
    (hn : b+r = X.card) (h : BoundaryBound X b) :
    (∑ z ∈ deltas X, (2/3:ℚ)^displacementLoss X z) ≤
      (X.card:ℚ)/r*(20*b/3+24)*(2/3:ℚ)^b := by
  let u := (X.card:ℚ)/r
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have step (j : ℕ) :
      u*budget b (j+1) + u*multiplicity b j*((1-(2/3:ℚ))*(2/3:ℚ)^j) ≤ u*budget b j := by
    rw [mul_assoc, ← mul_add, budget_step]
  have hbase : u*multiplicity b X.card * (2/3:ℚ)^X.card ≤ u*budget b X.card := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (budget_end b _) hu
  have ht := finite_tail_bound (deltas X) (fun z => displacementLoss X z-b) (x:=2/3)
    (by norm_num) (by norm_num) X.card 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun z _ => by dsimp only [displacementLoss]; omega)
    (fun j => u*multiplicity b j) (fun j => u*budget b j)
    (shift_prefix X hb hr hn) hbase step
  have hzero : budget b 0 = (20:ℚ)*b/3+24 := by norm_num [budget]; ring
  dsimp only at ht
  rw [hzero] at ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2/3:ℚ)^b))
  rw [sum_mul]
  apply sum_congr rfl
  intro z hz
  have hle : b ≤ displacementLoss X z := Nat.le_sub_of_add_le (h z (mem_deltas.mp hz).1)
  rw [← pow_add,Nat.sub_add_cancel hle]

end Grid.OverlapBound
