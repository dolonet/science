import SixFullCertificate
import Mathlib.Algebra.CharP.Reduced

namespace Andreev.SixCheck

open Polynomial

/-- The program with only the indexed switch set. -/
def unitSwitch (j : Fin 6) : Fin 64 :=
  ⟨2^j.val, pow_lt_pow_right (by decide : 1 < 2) j.isLt⟩

/-- The full ten-bit first-site second readings, in switch order. -/
def fullCode (j : Fin 6) : Fin 1024 :=
  ([673,343,368,574,277,914] : List (Fin 1024)).get j

/-- Their low six bits are the columns used by the gate truth-table proof. -/
theorem fullCode_low : ∀ j, (fullCode j).val % 64 = (Six.phi (unitSwitch j)).val := by
  decide

/-- The two-word coordinates of the square roots of the constant terms. -/
private def fullRootWord (j : Fin 6) : ℕ :=
  [977920,413696,670720,1018880,809984,87040].get j

private theorem root_word_lt : ∀ j, fullRootWord j < 1048576 := by decide

private theorem root_word_square :
    ∀ j, km (fullRootWord j) (fullRootWord j) = fullWitness j % 1048576 := by decide

private theorem normalized_word :
    ∀ j, fm (fullRootWord j / 1024) 575 = (fullCode j).val := by decide

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] (a b : K)
  (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (card : Fintype.card K = 2^20)

private noncomputable def unitPolynomial (j : Fin 6) : K[X] :=
  sixPolynomial (m := 90) a b (fun i => wt (fullWitness j) i.val)

private theorem unitPolynomial_pass (j : Fin 6) :
    SwitchPass a b false false false (unitSwitch j) (unitPolynomial a b j) := by
  rw [switch_iff a b ha hb, ← encoded_iff a b ha hb card, unitPolynomial, encoded_word a b ha hb card]
  intro i
  rw [fullWitness_equations, join_target, target_bits]
  have eq : 2^(620+j.val) = (2^j.val) <<< 620 := by
    rw [Nat.shiftLeft_eq, ← pow_add, Nat.add_comm]
  rw [eq]
  have hbit : wt ((2^j.val) <<< 620) i.val =
      if 620 ≤ i.val then wt (2^j.val) (i.val-620) else 0 := by
    by_cases h : 620 ≤ i.val <;> simp [wt, Nat.testBit_shiftLeft, h]
  rw [hbit]
  by_cases h570 : i.val < 570
  · simp [h570, show ¬ 620 ≤ i.val by omega]
  by_cases h600 : i.val < 600
  · simp [h570, h600, show ¬ 620 ≤ i.val by omega]
  by_cases h620 : i.val < 620
  · simp [h570, h600, h620, show ¬ 620 ≤ i.val by omega]
  · simp [h570, h600, h620, show 620 ≤ i.val by omega, unitSwitch]

private theorem unitPolynomial_constant (j : Fin 6) :
    (unitPolynomial a b j).eval 0 = kval a b (fullWitness j % 1048576) := by
  rw [← coeff_zero_eq_eval_zero, unitPolynomial,
    show (0 : ℕ) = (0 : Fin 90).val from rfl, sixPolynomial_coeff, ← sixWord_wt]
  unfold sixCoefficient
  congr 1
  funext k
  have bit_eq : (fullWitness j % 1048576).testBit k.val = (fullWitness j).testBit k.val := by
    change (fullWitness j % 2^20).testBit k.val = _
    rw [Nat.testBit_mod_two_pow]
    simp [k.isLt]
  have index : (finProdFinEquiv ((0 : Fin 90), k)).val = k.val := by
    rw [finProdFinEquiv_apply_val]
    simp
  dsimp only
  rw [index]
  simp [wt, bit_eq]

private theorem unitPolynomial_root (j : Fin 6) :
    rootAt (unitPolynomial a b j) 0 = kval a b (fullRootWord j) := by
  apply frobenius_inj K 2
  change rootAt (unitPolynomial a b j) 0 ^ 2 = kval a b (fullRootWord j) ^ 2
  rw [rootAt_sq card, unitPolynomial_constant, ← root_word_square, pow_two,
    kval_km a b ha hb (root_word_lt j)]

/-- In every field with the displayed roots and size, each unit program
with all first readings zero has the printed full second reading at site zero. -/
theorem unitSwitch_full_code (j : Fin 6) (U : K[X])
    (pass : SwitchPass a b false false false (unitSwitch j) U) :
    cZero a b U = fval a (fullCode j).val := by
  obtain ⟨V, _, unique⟩ := switch_unique a b ha hb card false false false (unitSwitch j)
  have heq : U = unitPolynomial a b j :=
    (unique U pass).trans (unique _ (unitPolynomial_pass a b ha hb card j)).symm
  rw [heq, cZero, unitPolynomial_root a b ha hb card, highPart, kval_high a b ha hb,
    div_eq_mul_inv, inv_eq_of_mul_eq_one_right (base_product a b ha hb)]
  have hhigh : fullRootWord j / 1024 < 1024 :=
    Nat.div_lt_of_lt_mul (show fullRootWord j < 1024 * 1024 from root_word_lt j)
  rw [← fval_fm a ha _ _ hhigh, normalized_word]

/-- Equivalently, take the square root first and divide by β P_B(0). -/
theorem unitSwitch_quotient (j : Fin 6) (U : K[X])
    (pass : SwitchPass a b false false false (unitSwitch j) U) :
    rootAt U 0 / (b * siteProduct a b 0 sixB) = fval a (fullCode j).val := by
  have first : firstValue a b U 0 = 0 := by simpa [suppliedBit] using pass.2.1 0
  rw [← cZero_of_first_zero a b ha hb card U first]
  exact unitSwitch_full_code a b ha hb card j U pass

/-- The table checks alone have exactly one solution for each unit program
at zero first readings. Its full quotient is the printed ten-bit code. -/
theorem unitSwitch_certified (j : Fin 6) :
    (∃! U : K[X], SwitchPass a b false false false (unitSwitch j) U) ∧
    ∀ U : K[X], SwitchPass a b false false false (unitSwitch j) U →
      rootAt U 0 / (b * siteProduct a b 0 sixB) = fval a (fullCode j).val :=
  ⟨switch_unique a b ha hb card false false false (unitSwitch j),
    fun U pass => unitSwitch_quotient a b ha hb card j U pass⟩

end Andreev.SixCheck

#print axioms Andreev.SixCheck.fullCode_low
#print axioms Andreev.SixCheck.unitSwitch_full_code
#print axioms Andreev.SixCheck.unitSwitch_quotient

#print axioms Andreev.SixCheck.unitSwitch_certified
