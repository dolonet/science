import Grid.SharpMass
import Grid.LossWindowLimits

/-! Quadratic sharpness in Theorem 9, with explicit relative errors. -/
namespace Grid.SharpLine
open Finset Estimates

noncomputable def target (m : ℕ) :=
  ((boundary (signed m):ℚ)^2/18)*(2/3:ℚ)^boundary (signed m)

noncomputable def total (m : ℕ) := ((searches (signed m)).card:ℚ)/3^(signed m).card

noncomputable def failures (m : ℕ) :=
  ((searches (signed m) \ good (signed m)).card:ℚ)/3^(signed m).card

private theorem lin_bound {b q F V R : ℚ} (hb : 5 ≤ b) (hq : 0 < q)
    (hl : (b^2+b-2)/18*q ≤ V) (hu : V ≤ (b^2+7*b+18)/18*q)
    (hr : R ≤ q/6) (hr₀ : 0 ≤ R) (hf : V - R ≤ F) (hf' : F ≤ V-R + 4*q) :
    |F/(b^2/18*q) - 1| ≤ 25/b := by
  have ht : 0 < b^2/18*q := by positivity
  have h₀ : b^2/18*q ≤ F := by
    linarith only [hl,hr,hf,mul_le_mul_of_nonneg_right hb hq.le]
  have hid : 25/b*(b^2/18*q) = 25*b/18*q := by field_simp; ring
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff ht).mpr (by simpa using h₀))),
      sub_le_iff_le_add,div_le_iff ht,add_mul,hid]
  linarith only [hu,hf',hr₀,mul_le_mul_of_nonneg_right hb hq.le]

theorem signed_error (m : ℕ) (hm : 4 ≤ m) :
    |failures m / target m - 1| ≤ 25/(boundary (signed m):ℚ) := by
  let X := signed m
  have hn : 1 < X.card := by rw [show X = signed m from rfl, signed_size]; omega
  have he : boundary X = 2*m-2 := signed_loss (by omega)
  have hc : X.card = boundary X+2 := by rw [he]; dsimp only [X]; rw [signed_size]; omega
  obtain ⟨hl,hu⟩ := signed_mass hc
  obtain ⟨hf,hf'⟩ := lossWindow_failures_split X anchor hn
  have ht := lossWindow_multiple_start_mass_lt X anchor inferInstance
    (fun _ _ _ h => add_lt_add_right h _) (attained hn).1
  have hb : (5:ℚ) ≤ boundary X := by exact_mod_cast (show 5 ≤ boundary X by omega)
  exact lin_bound hb (by positivity) hl hu (lossWindow_empty_correction X anchor hn)
    (by positivity) hf (hf'.trans (add_le_add_left ht.le _))

theorem signed_numerator : Equivalent failures target := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (25/ε)
  refine ⟨max 4 m,fun k hk => ?_⟩
  have hke : m ≤ boundary (signed k) := by rw [signed_loss (by omega)]; omega
  have hlt : 25/ε < (boundary (signed k):ℚ) := hm.trans_le (by exact_mod_cast hke)
  have hp : (0:ℚ) < boundary (signed k) := (by positivity : 0 < 25/ε).trans hlt
  exact (signed_error k (by omega)).trans_lt (by
    rw [div_lt_iff hp,mul_comm]
    exact (div_lt_iff hε).mp hlt)

theorem signed_denominator : Converges total 1 := by
  apply geometric_limit (n₀:=2) (K:=4) (z:=2/3) (by norm_num) (by norm_num) (by norm_num)
  intro k hk
  have hn : 1 < (signed k).card := by rw [signed_size]; omega
  have hlow : 1 ≤ total k := by
    rw [total,le_div_iff (by positivity),one_mul]
    exact_mod_cast lossWindow_searches_lower _ anchor hn
  have hhigh := lossWindow_searches_upper (signed k) anchor inferInstance
    (fun _ _ _ h => add_lt_add_right h _) (card_pos.mp (by omega)) (attained hn).1
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  apply le_trans (sub_le_iff_le_add.mpr (by rw [add_comm]; exact hhigh.le))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by rw [signed_loss hk]; omega)) (by norm_num)

theorem quadratic_sharp :
    Equivalent (fun m => 1-((good (signed m)).card:ℚ)/(searches (signed m)).card)
      (fun m => ((boundary (signed m):ℚ)^2/18)*(2/3:ℚ)^boundary (signed m)) := by
  intro ε hε
  obtain ⟨m,hm⟩ := quotient_limit signed_numerator signed_denominator ε hε
  refine ⟨max 2 m,fun k hk => ?_⟩
  have hn : 1 < (signed k).card := by rw [signed_size]; omega
  have he : 1-((good (signed k)).card:ℚ)/(searches (signed k)).card =
      failures k / total k := lossWindow_failure_ratio _ anchor hn
  change |(1-((good (signed k)).card:ℚ)/(searches (signed k)).card)/target k - 1| < ε
  rw [he, div_right_comm]
  exact hm k (by omega)

end Grid.SharpLine
