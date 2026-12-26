import Grid.LossWindowInvariance
import Grid.Asymptotic

/-! The boundary criterion for convergence of both search probabilities. -/

namespace Grid
open Finset Estimates White

/-- An elementary exponential majorant for the polynomial loss bound. -/
theorem lossWindow_polynomial_decay (b : ℕ) :
    ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b ≤ 65536*(9/10:ℚ)^b := by
  let q : ℚ := 7/8
  have hp : 0 < q := by norm_num [q]
  have hs := single_le_sum (s:=range (b+1)) (f:=fun i : ℕ => ((i:ℚ)+1)*q^i)
    (fun i _ => by positivity) (show b ∈ range (b+1) by simp)
  have he := hs.trans (triangular_le hp.le (by norm_num [q]) _)
  have hq : (1:ℚ)/(1-q)^2 = 64 := by norm_num [q]
  rw [hq] at he
  dsimp only at he
  have h₀ : 0 ≤ (b:ℚ) := by positivity
  have h₁ : (b:ℚ)+4 ≤ 4*((b:ℚ)+1) := by linarith only [h₀]
  have h₂ : ((b:ℚ)+4)*q^b ≤ 256 := by
    have hh := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le b)
    linarith only [hh,he]
  have h₃ : (2/3:ℚ)^b ≤ (q^2*(9/10))^b :=
    pow_le_pow_left (by norm_num) (by norm_num [q]) b
  calc
    _ ≤ ((b:ℚ)+4)^2 * (q^2*(9/10))^b := by
      exact mul_le_mul (by nlinarith only [h₀]) h₃ (by positivity) (by positivity)
    _ = (((b:ℚ)+4)*q^b)^2*(9/10:ℚ)^b := by
      rw [mul_pow,pow_right_comm q 2 b,← mul_assoc,← mul_pow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_left (by positivity : 0 ≤ ((b:ℚ)+4)*q^b) h₂ 2

private theorem lossWindow_coarse_lower {b n : ℕ}
    (h : (1/3:ℚ)^n ≤ (2/3:ℚ)^b/6) :
    (2/3:ℚ)^b/5 ≤ ((4/3:ℚ)*(2/3:ℚ)^b-2*(1/3:ℚ)^n)/(1+4*(2/3:ℚ)^b) := by
  have hp := pow_nonneg (by norm_num : (0:ℚ) ≤ 2/3) b
  have h₁ := pow_le_one b (by norm_num : (0:ℚ) ≤ 2/3) (by norm_num)
  have hu : 1+4*(2/3:ℚ)^b ≤ 5 := by linarith only [h₁]
  have hl : (2/3:ℚ)^b ≤ (4/3:ℚ)*(2/3:ℚ)^b-2*(1/3:ℚ)^n := by linarith only [h]
  exact (div_le_div_of_nonneg_left hp (by positivity) hu).trans
    (div_le_div_of_nonneg_right hl (by positivity))

private theorem lossWindow_limit_criterion {p : ℕ → ℚ} {b : ℕ → ℕ}
    (hl : ∀ j, (2/3:ℚ)^b j/5 ≤ 1-p j)
    (hu : ∀ j, 1-p j ≤ ((b j:ℚ)^2+5*b j+16)*(2/3:ℚ)^b j) :
    Converges p 1 ↔ Grows b := by
  constructor
  · intro h k
    obtain ⟨m,hm⟩ := h ((2/3:ℚ)^k/5) (by positivity)
    refine ⟨m,fun j hj => ?_⟩
    by_contra hn
    have hh := (abs_lt.mp (hm j hj)).1
    have hp : (2/3:ℚ)^k ≤ (2/3:ℚ)^b j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge hn)
    linarith only [hh,hp,hl j]
  · intro hg ε he
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
      (div_pos he (by norm_num : (0:ℚ) < 65536)) (by norm_num : (9/10:ℚ) < 1)
    obtain ⟨m,hm⟩ := hg k
    refine ⟨m,fun j hj => ?_⟩
    have hp : (9/10:ℚ)^b j ≤ (9/10:ℚ)^k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm j hj)
    have hh := (lt_div_iff (by norm_num : (0:ℚ) < 65536)).mp (lt_of_le_of_lt hp hk)
    have h₁ := (hu j).trans (lossWindow_polynomial_decay (b j))
    have h₀ : 0 ≤ 1-p j := (by positivity : 0 ≤ (2/3:ℚ)^b j/5).trans (hl j)
    rw [abs_lt]
    constructor <;> linarith only [h₀,h₁,hh,he]

/-- Along any sequence of windows of size at least two, either probability
tends to one precisely when the translation boundary tends to infinity.
The ambient groups and orders may vary with the index. -/
theorem lossWindow_sequence {G : ℕ → Type} [∀ j, AddCommGroup (G j)]
    [∀ j, DecidableEq (G j)] (X : (j : ℕ) → Finset (G j))
    (o : (j : ℕ) → Anchor (G j)) (ord : (j : ℕ) → LinearOrder (G j))
    (hadd : ∀ j, letI := ord j; ∀ x y v : G j, x < y → x+v < y+v)
    (hn : ∀ j, 1 < (X j).card) :
    let b := fun j => boundary (X j)
    let p := fun j => ((good (X j)).card:ℚ)/(searches (X j)).card
    let i := fun j => ((stablePart (X j) (searches (X j))).card:ℚ)/(searches (X j)).card
    (Converges p 1 ↔ Grows b) ∧ (Converges i 1 ↔ Grows b) := by
  intro b p i
  have hD (j : ℕ) := lossWindow_probability (X j) (o j) (ord j) (hadd j) (hn j)
  have hI (j : ℕ) := lossWindow_invariance_probability (X j) (o j) (ord j) (hadd j) (hn j)
  have hlow (j : ℕ) : (2/3:ℚ)^b j/5 ≤ 1-i j :=
    (lossWindow_coarse_lower (lossWindow_empty_correction (X j) (o j) (hn j))).trans (hI j).1
  have hDI (j : ℕ) : p j ≤ i j := by
    have hc : ((good (X j)).card:ℚ) ≤ (stablePart (X j) (searches (X j))).card := by
      exact_mod_cast card_le_card (good_subset_stablePart (X j))
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hlow' (j : ℕ) : (2/3:ℚ)^b j/5 ≤ 1-p j :=
    (hlow j).trans (sub_le_sub_left (hDI j) 1)
  exact ⟨lossWindow_limit_criterion hlow' (fun j => (hD j).2),
    lossWindow_limit_criterion hlow (fun j => (hI j).2)⟩

/-- The paper's lattice version, with no supplied anchor or order. -/
theorem lossWindow_lattice_sequence (d : ℕ → ℕ) (X : (j : ℕ) → Finset (Fin (d j) → ℤ))
    (hn : ∀ j, 1 < (X j).card) :
    let b := fun j => boundary (X j)
    let p := fun j => ((good (X j)).card:ℚ)/(searches (X j)).card
    let i := fun j => ((stablePart (X j) (searches (X j))).card:ℚ)/(searches (X j)).card
    (Converges p 1 ↔ Grows b) ∧ (Converges i 1 ↔ Grows b) := by
  refine lossWindow_sequence X (fun j => axes (Fin (d j)))
    (fun j => (Isolation.lexOrder (d j)).toLinearOrder) ?_ hn
  intro j
  intro x y v h
  obtain ⟨k,he,hlt⟩ := h
  exact ⟨k,fun i hi => congrArg (· + v i) (he i hi),add_lt_add_right hlt _⟩

end Grid
