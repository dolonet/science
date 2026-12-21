import UniversalCircuit
import OrderBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Bit

open Andreev.Unroll

/-- All addresses in the encoding of an input circuit have width at most its
size budget. There are three address tables and five unary or tag words. -/
theorem ToProgram.word_length (i : ToProgram) :
    i.word.length ≤ 10 * i.size.val^2 := by
  have hn := i.inputs
  have hm := i.fits
  have hs : i.size.val ≤ i.size.val * i.size.val :=
    Nat.le_mul_of_pos_left _ (by have := i.size.property; omega)
  have hmm := Nat.mul_le_mul hm hm
  have hnm := Nat.mul_le_mul hn hm
  simp only [ToProgram.word, sizeWord, circuitWord, wordPair_length,
    marks_length, List.length_ofFn, numericTable_length, pow_two]
  omega

theorem ToProgram.order :
    OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits) :=
  ToProgram.time.orderTime 10 ToProgram.word_length

theorem UniversalFamily.gateCount (u : UniversalFamily) :
    WordTime sizeWord (fun i => marks (u.gates i)) :=
  circuitWord_gateCount_time u.build

theorem programCount_time : WordTime sizeWord (fun i => marks (programCount i)) := by
  have size : WordTime sizeWord (fun i => marks i.val) := WordTime.self _
  exact (size.layout (fun i => i.property)).slots

theorem family_bound (u : UniversalFamily) (s : CircuitSize) :
    (u.gates s : ℝ) ≤ (2 * (u.factor : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val := by
  have hs : (2 : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast s.property
  have logOne : 1 ≤ Real.logb 2 (s.val : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs
  have power : (2 : ℝ)^Nat.log 2 s.val ≤ (s.val : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by have := s.property; omega : s.val ≠ 0)
  have logFloor : (Nat.log 2 s.val : ℝ) ≤ Real.logb 2 (s.val : ℝ) := by
    have le := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : 0 < (2 : ℝ)^Nat.log 2 s.val) power
    rwa [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at le
  have doubled : (Nat.log 2 s.val : ℝ) + 1 ≤ 2 * Real.logb 2 s.val := by
    linarith
  calc
    (u.gates s : ℝ) ≤ u.factor * ((s.val : ℝ) * ((Nat.log 2 s.val : ℝ) + 1)) := by
      exact_mod_cast u.size s
    _ ≤ u.factor * ((s.val : ℝ) * (2 * Real.logb 2 s.val)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left doubled (by positivity))
        (by positivity)
    _ = (2 * (u.factor : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val := by ring

#print axioms ToProgram.word_length
#print axioms ToProgram.order
#print axioms UniversalFamily.gateCount
#print axioms programCount_time
#print axioms family_bound

end Andreev.Bit
