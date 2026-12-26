import Grid.CookCostMultiply

namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

structure QuotRem where
  quotient : List Bool
  remainder : List Bool

/-- Process the most significant bits first by recursively handling a
little-endian input's tail. Each step attempts one subtraction. -/
def divideCore (divisor : List Bool) : List Bool → Scan QuotRem
  | [] => ⟨⟨[],[]⟩,1⟩
  | b :: bs =>
    let tail := divideCore divisor bs
    let shifted := b :: tail.value.remainder
    let diff := subtract false shifted divisor
    if diff.value.borrow then
      ⟨⟨false :: tail.value.quotient,shifted⟩,tail.visits+diff.visits+5⟩
    else
      ⟨⟨true :: tail.value.quotient,diff.value.word⟩,tail.visits+diff.visits+5⟩

theorem divideCore_invariant (divisor xs : List Bool) (hp : 0 < value divisor) :
    let out := (divideCore divisor xs).value
    value out.quotient * value divisor + value out.remainder = value xs ∧
      value out.remainder < value divisor := by
  induction xs with
  | nil => simpa [divideCore] using hp
  | cons b bs ih =>
    let tail := (divideCore divisor bs).value
    let shifted := b :: tail.remainder
    let diff := (subtract false shifted divisor).value
    have ih' : value tail.quotient*value divisor+value tail.remainder = value bs ∧
        value tail.remainder < value divisor := ih
    have hb := toNat_bound b
    have hs : value shifted < 2*value divisor := by
      change b.toNat+2*value tail.remainder < _
      omega
    by_cases hn : diff.borrow = true
    · have hlt : value shifted < value divisor := (subtract_borrow shifted divisor).mp hn
      simp only [divideCore,show (subtract false (b :: (divideCore divisor bs).value.remainder)
        divisor).value.borrow = true from hn,if_true]
      refine ⟨?_,hlt⟩
      change (0+2*value tail.quotient)*value divisor+value shifted = b.toNat+2*value bs
      rw [Nat.zero_add,Nat.mul_assoc]
      change _ + (b.toNat+2*value tail.remainder) = _
      omega
    · have hle : value divisor ≤ value shifted :=
        Nat.le_of_not_lt (fun h => hn ((subtract_borrow shifted divisor).mpr h))
      have hd : value diff.word = value shifted-value divisor :=
        subtract_ordinary shifted divisor hle
      simp only [divideCore,show (subtract false (b :: (divideCore divisor bs).value.remainder)
        divisor).value.borrow ≠ true from hn,if_false]
      refine ⟨?_,by change value diff.word < value divisor; omega⟩
      change (1+2*value tail.quotient)*value divisor+value diff.word = b.toNat+2*value bs
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,hd]
      change _ + (b.toNat+2*value tail.remainder-value divisor) = _
      change value divisor ≤ b.toNat+2*value tail.remainder at hle
      omega

theorem divideCore_length (divisor xs : List Bool) :
    (divideCore divisor xs).value.remainder.length ≤ xs.length+divisor.length := by
  induction xs with
  | nil => simp [divideCore]
  | cons b bs ih =>
    simp only [divideCore,List.length_cons]
    split
    · simp only [List.length_cons]
      omega
    · rw [subtract_length]
      simp only [List.length_cons]
      omega

theorem divideCore_visits (divisor xs : List Bool) :
    (divideCore divisor xs).visits ≤ xs.length*(22*(xs.length+divisor.length)+6)+1 := by
  induction xs with
  | nil => simp [divideCore]
  | cons b bs ih =>
    have hm : bs.length*(22*(bs.length+divisor.length)+6) ≤
        bs.length*(22*(bs.length+1+divisor.length)+6) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [divideCore,show (b :: bs).length = bs.length+1 by simp,Nat.add_mul,one_mul]
    have hb := subtract_visits false (b :: (divideCore divisor bs).value.remainder) divisor
    have hl := divideCore_length divisor bs
    simp only [List.length_cons] at hb
    dsimp only
    split <;> (dsimp only; omega)

def nonzero : List Bool → Scan Bool
  | [] => ⟨false,1⟩
  | b :: bs =>
    if b then ⟨true,2⟩ else
      let tail := nonzero bs
      ⟨tail.value,tail.visits+2⟩

theorem nonzero_value (xs : List Bool) : (nonzero xs).value = true ↔ 0 < value xs := by
  induction xs with
  | nil => simp [nonzero]
  | cons b bs ih => cases b <;> simp [nonzero,ih]

theorem nonzero_visits (xs : List Bool) : (nonzero xs).visits ≤ 2*xs.length+1 := by
  induction xs with
  | nil => simp [nonzero]
  | cons b bs ih => cases b <;> simp [nonzero] <;> omega

def divide (xs divisor : List Bool) : Scan QuotRem :=
  let hasDigit := nonzero divisor
  if hasDigit.value then
    let out := divideCore divisor xs
    ⟨out.value,hasDigit.visits+out.visits+1⟩
  else ⟨⟨[],xs⟩,hasDigit.visits+1⟩

theorem divide_value (xs divisor : List Bool) :
    let out := (divide xs divisor).value
    value out.quotient = value xs / value divisor ∧
      value out.remainder = value xs % value divisor := by
  unfold divide
  dsimp only
  by_cases hn : (nonzero divisor).value = true
  · rw [if_pos hn]
    obtain ⟨he,hr⟩ := divideCore_invariant divisor xs ((nonzero_value divisor).mp hn)
    let q := value (divideCore divisor xs).value.quotient
    let r := value (divideCore divisor xs).value.remainder
    change q*value divisor+r = value xs at he
    change r < value divisor at hr
    change q = value xs/value divisor ∧ r = value xs%value divisor
    have hq : value xs/value divisor = q := Nat.div_eq_of_lt_le (by omega) (by
      simp only [Nat.succ_mul]
      omega)
    refine ⟨hq.symm,?_⟩
    have hx := Nat.mod_add_div (value xs) (value divisor)
    rw [hq,Nat.mul_comm (value divisor)] at hx
    omega
  · rw [if_neg hn]
    have hz : value divisor = 0 := Nat.eq_zero_of_not_pos
      (fun h => hn ((nonzero_value divisor).mpr h))
    simp [hz]

theorem divide_visits (xs divisor : List Bool) :
    (divide xs divisor).visits ≤ xs.length*(22*(xs.length+divisor.length)+6)+2*divisor.length+3 := by
  have hn := nonzero_visits divisor
  have hd := divideCore_visits divisor xs
  unfold divide
  dsimp only
  split <;> (dsimp only; omega)

end Grid.Pipeline.Binary
