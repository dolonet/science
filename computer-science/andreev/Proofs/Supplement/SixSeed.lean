import SixValue
import SixInternal
import SixFill
import SixPair

namespace Andreev.SixCheck

open Polynomial PairPlane

variable {K : Type*} [Field K] [CharP K 2]

-- Coefficients in ascending degree order, using the two-word field numbering.
private def seedCoeffs (j : Fin 3) : List ℕ :=
  if j.val = 0 then
    [1, 217926, 521497, 136946, 367194, 860603, 141023, 867013, 499575, 947611,
     259639, 992947, 656727, 392345, 27990, 307623, 88285, 886814, 607678, 551701,
     682718, 539408, 690518, 135920, 81462, 222200, 440662, 959640, 163158, 342]
  else if j.val = 1 then
    [645120, 30721, 473927, 383582, 731308, 477942, 605005, 313746, 247639, 35872,
     166331, 344972, 933183, 152680, 537841, 262567, 403456, 850141, 725187, 860541,
     793192, 996534, 592806, 100080, 294912, 967222, 895438, 841880, 162816, 342]
  else
    [30720, 35782, 609961, 839678, 595015, 751878, 159550, 188099, 178596, 306279,
     552356, 25931, 394371, 516158, 504185, 203525, 515360, 186025, 1026510, 799647,
     836745, 44762, 68330, 38088, 239193, 656759, 607229, 555591, 983431, 890]

private theorem seedCoeffs_length (j : Fin 3) : (seedCoeffs j).length = 30 := by
  fin_cases j <;> rfl

private theorem seedCoeffs_lt (j : Fin 3) : ∀ t ∈ seedCoeffs j, t < 1048576 := by
  have h : (seedCoeffs j).all (fun t => decide (t < 1048576)) = true := by
    fin_cases j <;> rfl
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private noncomputable def seedPoly (a b : K) : List ℕ → K[X]
  | [] => 0
  | t :: ts => C (kval a b t) + X * seedPoly a b ts

private theorem seedPoly_degree (a b : K) (ts : List ℕ) :
    (seedPoly a b ts).degree < (ts.length : WithBot ℕ) := by
  induction ts with
  | nil => simp [seedPoly]
  | cons t ts ih =>
    rw [degree_lt_iff_coeff_zero] at ih ⊢
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have hn' : ts.length ≤ n := by simpa using hn
      simp [seedPoly, coeff_X_mul, coeff_C, ih n hn']

private def horner (u : PairPlane) : List ℕ → PairPlane
  | [] => fill 1807 0
  | t :: ts => (fill 1807 t).add (u.mul (horner u ts))

private theorem horner_eval (a b : K) (ha : a^10 = a^3 + 1) (hb : b^2 + b = a^7)
    (u : PairPlane) (ts : List ℕ) (ht : ∀ t ∈ ts, t < 1048576) (i : ℕ) (hi : i < 1807) :
    kval a b ((horner u ts).read i) = (seedPoly a b ts).eval (kval a b (u.read i)) := by
  induction ts with
  | nil => simp [horner, read_fill 1807 0 i hi (by decide), kval_zero, seedPoly]
  | cons t ts ih =>
    rw [horner, val_add, read_fill 1807 t i hi (ht t (by simp)), val_mul a b ha hb,
      ih (fun s hs => ht s (List.mem_cons_of_mem _ hs))]
    simp [seedPoly]

private def seedMask (j : Fin 3) : TenPlane :=
  ⟨(2^10 - 1) <<< (570 + 10*j.val), 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem horner_mask (j : Fin 3) :
    (internalWords.mul (horner siteWords (seedCoeffs j))).hi.mask (2^620 - 1) = seedMask j := by
  fin_cases j <;> rfl

private theorem seedMask_read (j : Fin 3) (i : ℕ) :
    (seedMask j).read i = if 570 + 10*j.val ≤ i ∧ i < 580 + 10*j.val then 1 else 0 := by
  have hbit : ((2^10 - 1 : ℕ) <<< (570 + 10*j.val)).testBit i =
      decide (570 + 10*j.val ≤ i ∧ i < 580 + 10*j.val) := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 570 + 10*j.val ≤ i
    · have hlt : i - (570 + 10*j.val) < 10 ↔ i < 580 + 10*j.val := by omega
      simp [h, hlt]
    · simp [h]
  simp only [seedMask, TenPlane.read, hbit, Nat.zero_testBit, Nat.bit_false, bit0_zero]
  split <;> simp [*]

private theorem seed_const (a b : K) (t : ℕ) (ts : List ℕ) :
    (seedPoly a b (t::ts)).eval 0 = kval a b t := by
  rw [seedPoly, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]

/-- The three degree-bounded seeds isolate the three blocks of first readings. -/
theorem six_seed_values (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (j : Fin 3) :
    ∃ Z : K[X], Z.degree < 30 ∧
      highPart (Z.eval 0) = fval a (if j.val = 0 then 0 else if j.val = 1 then 630 else 30) ∧
      ∀ i : ℕ, i < 620 →
      highPart (kval a b (internalFactor i) * Z.eval (kval a b (sixSite i))) =
        if 570+10*j.val ≤ i ∧ i < 580+10*j.val then (1:K) else 0 := by
  refine ⟨seedPoly a b (seedCoeffs j), ?_, ?_, fun i hi => ?_⟩
  · simpa only [seedCoeffs_length] using seedPoly_degree a b (seedCoeffs j)
  · fin_cases j
    · change highPart ((seedPoly a b (1::(seedCoeffs 0).tail)).eval 0) = fval a 0
      rw [seed_const, highPart, kval_high a b ha hb]
    · change highPart ((seedPoly a b (645120::(seedCoeffs 1).tail)).eval 0) = fval a 630
      rw [seed_const, highPart, kval_high a b ha hb]
    · change highPart ((seedPoly a b (30720::(seedCoeffs 2).tail)).eval 0) = fval a 30
      rw [seed_const, highPart, kval_high a b ha hb]
  · let u := internalWords.mul (horner siteWords (seedCoeffs j))
    have hw : i < 1807 := by omega
    have hv : kval a b (u.read i) =
        kval a b (internalFactor i) * (seedPoly a b (seedCoeffs j)).eval (kval a b (sixSite i)) := by
      dsimp only [u]
      rw [val_mul a b ha hb, internalWords_read i hi,
        horner_eval a b ha hb siteWords _ (seedCoeffs_lt j) i hw, siteWords_read_eq i hw]
    have hm : (2^620 - 1 : ℕ).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]
      simp [hi]
    have hr : u.hi.read i = if 570+10*j.val ≤ i ∧ i < 580+10*j.val then 1 else 0 := by
      have hm' := congrArg (fun p : TenPlane => p.read i) (horner_mask j)
      change (u.hi.mask (2^620 - 1)).read i = (seedMask j).read i at hm'
      simpa only [TenPlane.read_mask, hm, if_true, seedMask_read] using hm'
    have hdiv : u.read i / 1024 = u.hi.read i := by
      have hlo := u.lo.read_lt i
      simp only [PairPlane.read, pair]
      omega
    rw [← hv, highPart, kval_high a b ha hb, hdiv, hr]
    split
    · simpa only [pow_zero] using fval_two_pow a 0 (by decide)
    · exact fval_zero a

/-- The three degree-bounded seeds isolate the three blocks of first readings. -/
theorem six_seed (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (j : Fin 3) :
    ∃ Z : K[X], Z.degree < 30 ∧ ∀ i : ℕ, i < 620 →
      highPart (kval a b (internalFactor i) * Z.eval (kval a b (sixSite i))) =
        if 570+10*j.val ≤ i ∧ i < 580+10*j.val then (1:K) else 0 := by
  obtain ⟨Z,hz,_,he⟩ := six_seed_values a b ha hb j
  exact ⟨Z,hz,he⟩

end Andreev.SixCheck

#print axioms Andreev.SixCheck.six_seed
