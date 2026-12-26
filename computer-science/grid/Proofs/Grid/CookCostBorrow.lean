import Grid.CookCostBinary

namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def differenceDigit (a b borrow : Bool) : Bool × Bool :=
  (xor (xor a b) borrow,(!a && (b || borrow)) || (b && borrow))

theorem differenceDigit_correct (a b borrow : Bool) :
    (differenceDigit a b borrow).1.toNat+b.toNat+borrow.toNat =
      a.toNat+2*(differenceDigit a b borrow).2.toNat := by
  cases a <;> cases b <;> cases borrow <;> decide

structure Difference where
  word : List Bool
  borrow : Bool

private def subtractStep (a b borrow : Bool) (rest : Bool → Scan Difference) : Scan Difference :=
  let step := differenceDigit a b borrow
  let next := rest step.2
  ⟨⟨step.1 :: next.value.word,next.value.borrow⟩,next.visits+11⟩

def subtract (borrow : Bool) : List Bool → List Bool → Scan Difference
  | [], [] => ⟨⟨[],borrow⟩,1⟩
  | a :: as, [] => subtractStep a false borrow (fun c => subtract c as [])
  | [], b :: bs => subtractStep false b borrow (fun c => subtract c [] bs)
  | a :: as, b :: bs => subtractStep a b borrow (fun c => subtract c as bs)
termination_by xs ys => xs.length+ys.length

theorem subtract_value (borrow : Bool) (xs ys : List Bool) :
    let out := (subtract borrow xs ys).value
    value out.word + value ys+borrow.toNat = value xs+2^out.word.length*out.borrow.toNat := by
  match xs, ys with
  | [], [] => simp [subtract]
  | a :: as, [] =>
    rw [subtract]
    simp only [subtractStep,value_cons,value_nil,List.length_cons,pow_succ]
    have h := subtract_value (differenceDigit a false borrow).2 as []
    simp only [value_nil,Nat.add_zero] at h
    have d := differenceDigit_correct a false borrow
    simp only [Bool.toNat_false,Nat.add_zero] at d
    rw [Nat.mul_right_comm]
    omega
  | [], b :: bs =>
    rw [subtract]
    simp only [subtractStep,value_cons,value_nil,List.length_cons,pow_succ]
    have h := subtract_value (differenceDigit false b borrow).2 [] bs
    simp only [value_nil,Nat.zero_add] at h
    have d := differenceDigit_correct false b borrow
    simp only [Bool.toNat_false,Nat.zero_add] at d
    rw [Nat.mul_right_comm]
    omega
  | a :: as, b :: bs =>
    rw [subtract]
    simp only [subtractStep,value_cons,List.length_cons,pow_succ]
    have h := subtract_value (differenceDigit a b borrow).2 as bs
    dsimp only at h
    have d := differenceDigit_correct a b borrow
    rw [Nat.mul_right_comm]
    omega
termination_by xs.length+ys.length

theorem subtract_visits (borrow : Bool) (xs ys : List Bool) :
    (subtract borrow xs ys).visits ≤ 11*(xs.length+ys.length)+1 := by
  match xs, ys with
  | [], [] => simp [subtract]
  | a :: as, [] =>
    have h := subtract_visits (differenceDigit a false borrow).2 as []
    simp only [subtract,subtractStep,List.length_cons,List.length_nil] at h ⊢
    omega
  | [], b :: bs =>
    have h := subtract_visits (differenceDigit false b borrow).2 [] bs
    simp only [subtract,subtractStep,List.length_cons,List.length_nil] at h ⊢
    omega
  | a :: as, b :: bs =>
    have h := subtract_visits (differenceDigit a b borrow).2 as bs
    simp only [subtract,subtractStep,List.length_cons] at h ⊢
    omega
termination_by xs.length+ys.length

theorem subtract_length (borrow : Bool) (xs ys : List Bool) :
    (subtract borrow xs ys).value.word.length = max xs.length ys.length := by
  match xs, ys with
  | [], [] => simp [subtract]
  | a :: as, [] =>
    simp only [subtract,subtractStep,List.length_cons,List.length_nil,Nat.max_zero,add_right_cancel_iff]
    simpa using congrArg Nat.succ (subtract_length (differenceDigit a false borrow).2 as [])
  | [], b :: bs =>
    simp only [subtract,subtractStep,List.length_cons,List.length_nil,Nat.zero_max,add_right_cancel_iff]
    simpa using congrArg Nat.succ (subtract_length (differenceDigit false b borrow).2 [] bs)
  | a :: as, b :: bs =>
    simp only [subtract,subtractStep,List.length_cons]
    have h := subtract_length (differenceDigit a b borrow).2 as bs
    omega
termination_by xs.length+ys.length

theorem subtract_borrow (xs ys : List Bool) :
    (subtract false xs ys).value.borrow = true ↔ value xs < value ys := by
  have h := subtract_value false xs ys
  simp only [Bool.toNat_false,Nat.add_zero] at h
  have hb := value_lt_pow (subtract false xs ys).value.word
  cases he : (subtract false xs ys).value.borrow <;> simp [he] at h ⊢ <;> omega

theorem subtract_ordinary (xs ys : List Bool) (h : value ys ≤ value xs) :
    value (subtract false xs ys).value.word = value xs-value ys := by
  have hw := subtract_value false xs ys
  have hn : (subtract false xs ys).value.borrow = false :=
    Bool.eq_false_iff.mpr (fun he => not_lt_of_ge h ((subtract_borrow xs ys).mp he))
  simp [hn] at hw
  omega

end Grid.Pipeline.Binary
