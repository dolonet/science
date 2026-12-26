import Grid.LossWindowLimits
import Grid.LossWindowLineMasks
import Grid.LossWindowLineStarts

/-! Lower sharpness for the probability of failure, with actual search counts. -/

namespace Grid.LossWindowLine
open Finset Estimates White

noncomputable def dictionaryFailure (m : ℕ) : ℚ :=
  1-((good (window m)).card:ℚ)/(searches (window m)).card

noncomputable def invarianceFailure (m : ℕ) : ℚ :=
  1-((stablePart (window m) (searches (window m))).card:ℚ)/(searches (window m)).card

def leading (m : ℕ) : ℚ := (4/3:ℚ)*(2/3:ℚ)^m

/-- The mask event at the two neighboring shifts accounts for the leading
term. Other masks and searches with several positions have smaller mass. -/
theorem probability_upper {m : ℕ} (hm : 4 ≤ m) :
    dictionaryFailure m ≤ leading m + 12*(1/3:ℚ)^m +
      (((window m).card:ℚ)^2+4)*(2/3:ℚ)^((window m).card-2) := by
  let X := window m
  have hc : X.card = 2*m-1 := window_card (by omega)
  have hn : 1 < X.card := by omega
  have hmasks := badBlack_mass hm
  have hstarts := multiple_mass hm
  have hsplit := (lossWindow_failures_split X SharpLine.anchor hn).2
  change dictionaryFailure m ≤ leading m + 12*(1/3:ℚ)^m +
    ((X.card:ℚ)^2+4)*(2/3:ℚ)^(X.card-2)
  apply (lossWindow_probability_le_normalized X SharpLine.anchor hn).trans
  unfold leading
  dsimp only at hmasks hstarts
  change (∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A) ≤ _ at hmasks
  change (∑ T ∈ (shapes SharpLine.anchor X).erase (SharpLine.anchor.norm {0}),
    ((byStart X T).card:ℚ)/3^X.card) ≤ _ at hstarts
  have he : ((X.card:ℚ)^2+4)*(2/3:ℚ)^(X.card-2) =
      (X.card:ℚ)^2*(2/3:ℚ)^(X.card-2)+4*(2/3:ℚ)^(X.card-2) := by ring
  rw [he]
  linarith only [hmasks,hstarts,hsplit,pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) X.card]

private theorem probability_sandwich {m : ℕ} (hm : 4 ≤ m) :
    let n := (window m).card
    let L := (leading m-2*(1/3:ℚ)^n)/(1+4*(2/3:ℚ)^m)
    let U := leading m+12*(1/3:ℚ)^m+((n:ℚ)^2+4)*(2/3:ℚ)^(n-2)
    L ≤ invarianceFailure m ∧ invarianceFailure m ≤ dictionaryFailure m ∧
      dictionaryFailure m ≤ U := by
  let X := window m
  have hc : X.card = 2*m-1 := window_card (by omega)
  have hn : 1 < X.card := by omega
  have hl := (lossWindow_invariance_probability X SharpLine.anchor
    (inferInstance : LinearOrder ℤ) (fun _ _ _ h => add_lt_add_right h _) hn).1
  change ((4/3:ℚ)*(2/3:ℚ)^boundary X-2*(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^boundary X)
    ≤ invarianceFailure m at hl
  rw [show boundary X = m from boundary_window hm] at hl
  have hs : (0:ℚ) ≤ (searches X).card := by positivity
  have hcard : ((good X).card:ℚ) ≤ (stablePart X (searches X)).card := by
    exact_mod_cast card_le_card (good_subset_stablePart X)
  exact ⟨hl,sub_le_sub_left (div_le_div_of_nonneg_right hcard hs) 1,probability_upper hm⟩

private theorem sharpness_error {m : ℕ} (hm : 4 ≤ m) {f : ℚ}
    (hl : (leading m-2*(1/3:ℚ)^(window m).card)/(1+4*(2/3:ℚ)^m) ≤ f)
    (hu : f ≤ leading m+12*(1/3:ℚ)^m+
      (((window m).card:ℚ)^2+4)*(2/3:ℚ)^((window m).card-2)) :
    |f/leading m-1| ≤ 885000*(9/10:ℚ)^m := by
  let n := (window m).card
  let Q := leading m
  let a := (2/3:ℚ)^m
  let b := (1/3:ℚ)^m
  let c := (1/2:ℚ)^m
  let r := (9/10:ℚ)^m
  let C := (2*(1/3:ℚ)^n)/Q
  let R := f/Q
  have hn : n = 2*m-1 := window_card (by omega)
  have ha : 0 < a := by dsimp only [a]; positivity
  have HQ : Q = (4/3:ℚ)*a := rfl
  have hQ : 0 < Q := by rw [HQ]; positivity
  have hQa : a ≤ Q := by linarith only [HQ,ha]
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have har : a ≤ r := pow_le_pow_left (by norm_num) (by norm_num) _
  have hcr : c ≤ r := pow_le_pow_left (by norm_num) (by norm_num) _
  have hba : b/a = c := by
    dsimp only [a,b,c]
    rw [← div_pow]
    norm_num
  have hb : (1/3:ℚ)^n ≤ b :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (show m ≤ n by omega)
  have hC : C ≤ 2*r := by
    calc
      C ≤ 2*b/Q := div_le_div_of_nonneg_right (by linarith only [hb]) hQ.le
      _ ≤ 2*b/a := div_le_div_of_nonneg_left (by dsimp only [b]; positivity) ha hQa
      _ = 2*c := by rw [mul_div_assoc,hba]
      _ ≤ 2*r := by linarith only [hcr]
  have hL : (1-C)/(1+4*a) ≤ R := by
    change (Q-2*(1/3:ℚ)^n)/(1+4*a) ≤ f at hl
    have hh := div_le_div_of_nonneg_right hl hQ.le
    rw [div_right_comm,sub_div,div_self hQ.ne'] at hh
    exact hh
  have h₁ : 1-R ≤ 6*r := by
    have he : 1-(1-C)/(1+4*a) = (C+4*a)/(1+4*a) := by
      field_simp [show (1+4*a:ℚ) ≠ 0 from (by positivity : 0 < 1+4*a).ne']
      ring
    calc
      _ ≤ 1-(1-C)/(1+4*a) := sub_le_sub_left hL 1
      _ = (C+4*a)/(1+4*a) := he
      _ ≤ C+4*a := div_le_self (by dsimp only [C]; positivity) (by linarith only [ha])
      _ ≤ 6*r := by linarith only [hC,har]
  have hpow : (2/3:ℚ)^(n-2)/a = (2/3:ℚ)^(m-3) := by
    rw [show n-2 = m+(m-3) by omega,pow_add]
    change a*(2/3:ℚ)^(m-3)/a = _
    exact mul_div_cancel_left₀ _ ha.ne'
  have hshift : (2/3:ℚ)^(m-3) = (27/8:ℚ)*a := by
    have he : (2/3:ℚ)^m = (2/3:ℚ)^(m-3)*(2/3:ℚ)^3 := by
      conv_lhs => rw [show m = (m-3)+3 by omega,pow_add]
    rw [show a = (2/3:ℚ)^m from rfl,he]
    ring
  have hcard : (n:ℚ) = 2*(m:ℚ)-1 := by
    rw [hn,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hh : (n:ℚ)^2+4 ≤ 4*((m:ℚ)^2+5*m+16) := by
    rw [hcard]
    nlinarith only [show 0 ≤ (m:ℚ) by positivity]
  have h₂ : R-1 ≤ 884748*r := by
    change f ≤ Q + 12*b + ((n:ℚ)^2+4)*(2/3:ℚ)^(n-2) at hu
    calc
      R-1 = (f-Q)/Q := by dsimp only [R]; rw [sub_div,div_self hQ.ne']
      _ ≤ (12*b+((n:ℚ)^2+4)*(2/3:ℚ)^(n-2))/Q :=
        div_le_div_of_nonneg_right (by linarith only [hu]) hQ.le
      _ ≤ (12*b+((n:ℚ)^2+4)*(2/3:ℚ)^(n-2))/a :=
        div_le_div_of_nonneg_left (by dsimp only [b]; positivity) ha hQa
      _ = 12*c+((n:ℚ)^2+4)*(2/3:ℚ)^(m-3) := by
        rw [add_div,mul_div_assoc,mul_div_assoc,hba,hpow]
      _ ≤ 12*r+4*((m:ℚ)^2+5*m+16)*(2/3:ℚ)^(m-3) :=
        add_le_add (by linarith only [hcr]) (mul_le_mul_of_nonneg_right hh (by positivity))
      _ = 12*r+(27/2:ℚ)*(((m:ℚ)^2+5*m+16)*a) := by rw [hshift]; ring
      _ ≤ _ := by
        have h := lossWindow_polynomial_decay m
        change ((m:ℚ)^2+5*m+16)*a ≤ 65536*r at h
        linarith only [h]
  change |R-1| ≤ 885000*r
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hr]

/-- The interval-plus-powers family attains the leading constant 4/3 in the
dictionary failure probability. The index is shifted to start at m = 4. -/
theorem lower_sharpness :
    Equivalent (fun j => dictionaryFailure (j+4)) (fun j => leading (j+4)) := by
  apply geometric_limit_full (by norm_num : (0:ℚ) < 885000)
    (by norm_num : (0:ℚ) ≤ 9/10) (by norm_num) (n₀:=0)
  intro j _
  obtain ⟨hl,hi,hu⟩ := probability_sandwich (show 4 ≤ j+4 by omega)
  exact (sharpness_error (show 4 ≤ j+4 by omega) (hl.trans hi) hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_right j 4)) (by norm_num))

/-- The same leading constant is attained for failure of translation
invariance alone. -/
theorem lower_sharpness_invariance :
    Equivalent (fun j => invarianceFailure (j+4)) (fun j => leading (j+4)) := by
  apply geometric_limit_full (by norm_num : (0:ℚ) < 885000)
    (by norm_num : (0:ℚ) ≤ 9/10) (by norm_num) (n₀:=0)
  intro j _
  obtain ⟨hl,hi,hu⟩ := probability_sandwich (show 4 ≤ j+4 by omega)
  exact (sharpness_error (show 4 ≤ j+4 by omega) hl (hi.trans hu)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_right j 4)) (by norm_num))

end Grid.LossWindowLine
