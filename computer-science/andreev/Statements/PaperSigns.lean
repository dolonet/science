import PaperSignFields
import PaperPathsInput
import SignTime
import OrderBound

namespace Andreev.Paper

open Andreev.Bit Andreev.Signs

/-- Neither a row set nor a test polynomial is supplied to the algorithm. -/
structure SignInput where
  K : PathField
  odd : Odd K.q
  d : ℕ
  pos : 0 < d
  small : 2 * (d : ℝ) ≤ Real.sqrt K.q / 100

namespace SignInput

variable (i : SignInput)

noncomputable def word := wordPair i.K.word (marks i.d)

noncomputable def rows := signRows i.K.number i.d

noncomputable def output := List.ofFn (fun j => truthBit (i.K.number.elem j ∈ i.rows))

theorem characteristic : ringChar (AdjoinRoot i.K.f) ≠ 2 := by
  letI : CharP (AdjoinRoot i.K.f) i.K.p :=
    charP_of_injective_algebraMap' (ZMod i.K.p) (AdjoinRoot i.K.f) i.K.p
  rw [ringChar.eq _ i.K.p]
  intro eq
  have hp : Even i.K.p := eq.symm ▸ even_two
  exact Nat.odd_iff_not_even.mp i.odd (hp.pow_of_ne_zero i.K.irr.out.natDegree_pos.ne')

theorem bound : 100 * ((2 * i.d : ℕ) : ℝ) ≤ Real.sqrt i.K.q := by
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [i.small]

theorem length : i.word.length ≤ 5 * i.K.q ^ 2 := by
  have one : (1 : ℝ) ≤ i.K.q := by exact_mod_cast (show 1 ≤ i.K.q by have := i.K.q_ge_two; omega)
  have sq : Real.sqrt i.K.q ≤ (i.K.q : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have ht : (i.d : ℝ) ≤ i.K.q := by linarith [i.small]
  have hd : i.d ≤ i.K.q := by exact_mod_cast ht
  have m : i.K.q ≤ i.K.q ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
  rw [word, wordPair_length, marks_length]
  have := i.K.word_length
  omega

theorem cost : OrderTime (fun i : SignInput => i.K.q) word output := by
  have read := WordTime.self (fun i : SignInput => wordPair i.K.word (marks i.d))
  have field := (PathField.fieldTime (fun i => i)).pull SignInput.K read.left
  have h := field.signRowsTime (d := d) read.right pos bound
  exact WordTime.orderTime h 5 length

end SignInput

/-- Lemma 17. One fixed machine writes the membership mask in field
order. The same set detects both signs for every eligible polynomial. -/
theorem lemma17 :
    (∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
      ∀ d : ℕ, 0 < d → 2 * (d : ℝ) ≤ Real.sqrt (Fintype.card K) / 100 →
      let M := ⌈16 * (d : ℝ) * Real.sqrt (Fintype.card K)⌉₊
      ∃ R : Finset K, M ≤ R.card ∧ R.card < 3 * M ∧ Detects R d) ∧
    OrderTime (fun i : SignInput => i.K.q) SignInput.word SignInput.output ∧
    ∀ i : SignInput, let M := ⌈16 * (i.d : ℝ) * Real.sqrt i.K.q⌉₊
                     M ≤ i.rows.card ∧ i.rows.card < 3 * M ∧ Detects i.rows i.d :=
  ⟨fun _ _ _ odd _ pos small => sign_fields odd pos small,
    SignInput.cost, fun i => sign_rows i.K.f i.K.monic i.characteristic i.pos i.bound⟩

#print axioms SignInput.cost
#print axioms lemma17

end Andreev.Paper
