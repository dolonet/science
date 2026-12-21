import SixSites
import SixNumber
import SixExpand

namespace Andreev.SixCheck

def directionWeight (j : ℕ) : Fin 1024 :=
  ([843, 1014, 853, 637, 277, 180] : List (Fin 1024)).getD j 0

private def pairSlot (t : ℕ) : ℕ :=
  if t < 2048 then (t % 1024) / 2
  else 2 * ((t % 1024) / 4) + t % 2

def directionLambda (t : ℕ) : Fin 1024 :=
  let values : List (Fin 1024) :=
    if t < 2048 then [1014, 998, 354, 703, 461, 653]
    else [508, 305, 33, 851, 785, 335]
  values.getD (pairSlot t) 0

variable {K : Type*} [Field K]

/-- The normalized line direction at the site indexed by `i`. Removing the
conjugation bit from either member of a pair gives its representative's slot. -/
def direction (a b : K) (i : Fin 57) : K :=
  let t := auxSite i.val
  if t < 30 then b
  else if t < 36 then (fval a (directionWeight (t - 30)).val + (b + 1)) / (b + 1)
  else
    let d := if pairSlot t < 3 then 1 else b
    if t < bar t then d / (b + 1)
    else (d * (b + fval a (directionLambda t).val)) ^ 1024 / (b + 1)

/-- Inverse witnesses in site order, in the two-word numbering. -/
def invDirection (i : ℕ) : ℕ :=
  (List.replicate 27 602700 ++
    [962413, 263915, 82409, 289217, 702074, 491334,
     1025, 263915, 1025, 346277, 1025, 528023, 602701, 421382,
     602701, 685762, 602701, 109162,
     1025, 1025, 36338, 296061, 1025, 602701, 373919, 268153,
     602701, 602701, 202879, 467508]).getD i 0

private def dWord (t : ℕ) : ℕ := if pairSlot t < 3 then 1 else 1024

private def numeratorWord (t : ℕ) : ℕ :=
  if t < 30 then 128
  else if t < 36 then (directionWeight (t - 30)).val ^^^ 1025
  else if t < bar t then dWord t
  else bar (km (dWord t) (1024 ^^^ (directionLambda t).val))

private theorem kval_low (a b : K) {x : ℕ} (hx : x < 1024) :
    kval a b x = fval a x := by
  simpa only [pair, mul_zero, add_zero, fval_zero] using kval_pair a b hx 0

private theorem kval_beta (a b : K) : kval a b 1024 = b := by
  rw [show 1024 = pair 0 1 by rfl, kval_pair a b (by decide), fval_zero]
  rw [show fval a 1 = 1 by simpa using fval_two_pow a 0 (by decide), mul_one, zero_add]

variable [CharP K 2]

private theorem kval_betaBar (a b : K) : kval a b 1025 = b + 1 := by
  rw [show 1025 = (1024 ^^^ 1) by rfl, kval_xor, kval_beta, kval_one]

private theorem kval_bar (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) {x : ℕ} (hx : x < 1048576) :
    kval a b (bar x) = (kval a b x) ^ 1024 := by
  rw [bar, kval_xor, kval_low a b (show x / 1024 < 1024 by omega),
    ← kval_high a b ha hb x]
  calc
    _ = (kval a b x) ^ 1024 + (kval a b x + kval a b x) := by ac_rfl
    _ = _ := by simp

private theorem betaBar_ne_zero (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) : b + 1 ≠ 0 := by
  intro h
  have hb0 : b = 0 := by
    by_contra hb0
    exact pow_ne_zero 1024 hb0 ((beta_pow a b ha hb).trans h)
  simp [hb0] at h

private theorem dWord_lt (t : ℕ) : dWord t < 1048576 := by
  unfold dWord
  split <;> decide

private theorem kval_dWord (a b : K) (t : ℕ) :
    kval a b (dWord t) = (if pairSlot t < 3 then 1 else b) := by
  unfold dWord
  split
  · exact kval_one a b
  · exact kval_beta a b

private theorem direction_eq_div (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (i : Fin 57) :
    direction a b i = kval a b (numeratorWord (auxSite i.val)) / (b + 1) := by
  apply (eq_div_iff (betaBar_ne_zero a b ha hb)).2
  unfold direction numeratorWord
  generalize auxSite i.val = t
  by_cases hA : t < 30
  · have h128 : fval a 128 = a ^ 7 := fval_two_pow a 7 (by decide)
    rw [if_pos hA, if_pos hA, kval_low a b (by decide), h128, ← hb, pow_two, mul_add, mul_one]
  rw [if_neg hA, if_neg hA]
  have hbar := betaBar_ne_zero a b ha hb
  by_cases hB : t < 36
  · rw [if_pos hB, if_pos hB, div_mul_cancel₀ _ hbar, kval_xor,
      kval_low a b (directionWeight (t - 30)).isLt, kval_betaBar]
  rw [if_neg hB, if_neg hB]
  dsimp only
  by_cases hrep : t < bar t
  · rw [if_pos hrep, if_pos hrep, div_mul_cancel₀ _ hbar, kval_dWord]
  · rw [if_neg hrep, if_neg hrep, div_mul_cancel₀ _ hbar,
      kval_bar a b ha hb (km_lt (dWord_lt t) _), kval_km a b ha hb (dWord_lt t),
      kval_dWord, kval_xor, kval_beta, kval_low a b (directionLambda t).isLt]

private theorem inverseCertificate (i : Fin 57) :
    numeratorWord (auxSite i.val) < 1048576 ∧
      km (numeratorWord (auxSite i.val)) (invDirection i.val) = 1025 := by
  let valid := fun j : ℕ => decide
    (numeratorWord (auxSite j) < 1048576 ∧
      km (numeratorWord (auxSite j)) (invDirection j) = 1025)
  have checked : (List.range 57).all valid = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt))

/-- The inverse list is checked at every auxiliary site. -/
theorem direction_mul_invDirection (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (i : Fin 57) :
    direction a b i * kval a b (invDirection i.val) = 1 := by
  rcases inverseCertificate i with ⟨hbound, hkm⟩
  have hcertificate := congrArg (kval a b) hkm
  rw [kval_km a b ha hb hbound, kval_betaBar] at hcertificate
  rw [direction_eq_div a b ha hb i, div_mul_eq_mul_div, hcertificate,
    div_self (betaBar_ne_zero a b ha hb)]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.direction_mul_invDirection
