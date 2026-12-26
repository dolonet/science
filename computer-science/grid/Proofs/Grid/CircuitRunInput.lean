import Grid.CircuitRunWord

/-! The length pass starts with an empty binary counter and grows by
one bit only when the carry reaches its end. No maximum input length
or unary copy of the input is assumed. -/
namespace Grid.CircuitRun
open Grid.CircuitTape

def increment : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: increment l

theorem increment_value (l : List Bool) : littleValue (increment l) = littleValue l + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [increment,littleValue,ih,Bool.toNat] <;> omega

theorem increment_extent (l : List Bool) :
    (increment l).length ≤ l.length ∨
      ((increment l).length = l.length+1 ∧ littleValue l+1 = 2^l.length) := by
  induction l with
  | nil => exact Or.inr ⟨rfl,rfl⟩
  | cons a l ih =>
    cases a with
    | false => exact Or.inl le_rfl
    | true =>
      rcases ih with H | ⟨H,E⟩
      · exact Or.inl (Nat.succ_le_succ H)
      · right
        simp only [increment, List.length_cons, littleValue, Bool.toNat]
        constructor
        · omega
        · rw [pow_succ, ← E]
          change 1 + 2 * littleValue l + 1 = _; omega

theorem increment_fits (l : List Bool) (h : l.length ≤ (littleValue l).size) :
    (increment l).length ≤ (littleValue (increment l)).size := by
  rw [increment_value]
  rcases increment_extent l with he | ⟨he,hv⟩
  · exact he.trans (h.trans (Nat.size_le_size (Nat.le_succ _)))
  · rw [hv, Nat.size_pow, he]

def countInput : List Bool → List Bool → List Bool
  | [], seen => seen
  | _::tail, seen => countInput tail (increment seen)

theorem countInput_spec (input seen : List Bool) :
    littleValue (countInput input seen) = littleValue seen + input.length := by
  induction input generalizing seen with
  | nil => simp [countInput]
  | cons _ l ih => simp [countInput,ih,increment_value,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem countInput_fits (input seen : List Bool) (h : seen.length ≤ (littleValue seen).size) :
    (countInput input seen).length ≤ (littleValue (countInput input seen)).size := by
  induction input generalizing seen with
  | nil => exact h
  | cons _ _ ih => exact ih _ (increment_fits seen h)

def inputLength (bits : List Bool) : ℕ := littleValue (countInput bits [])

@[simp] theorem inputLength_spec (bits : List Bool) : inputLength bits = bits.length := by
  simpa [inputLength,littleValue] using countInput_spec bits []

theorem input_prefix_fits (bits : List Bool) (j : ℕ) :
    (countInput (bits.take j) []).length ≤ bits.length.size := by
  have H := countInput_fits (bits.take j) [] (by simp)
  have he : littleValue (countInput (bits.take j) []) = (bits.take j).length :=
    inputLength_spec (bits.take j)
  exact H.trans (Nat.size_le_size (by rw [he,List.length_take]; exact min_le_right ..))

end Grid.CircuitRun
