import Grid.GraphTapeLoop
import Grid.CircuitTapeSigned

/-! Schoolbook word operations used for graph labels. The bits of one
operand are read from most significant to least significant, with no
list of intermediate products, quotients or remainders. -/
namespace Grid.LogGraph.Tape
open Complexity.Stream ScanDigits

def divisionStep (d : ℕ) (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  let r := shiftBit p.2 b
  if r < d then (2*p.1,r) else (2*p.1+1,r-d)

private theorem div_invariant (d a : ℕ) (p : ℕ × ℕ) (b : Bool)
    (h : d*p.1+p.2 = a) (hr : p.2 < d) :
    let q := divisionStep d p b
    d*q.1+q.2 = shiftBit a b ∧ q.2 < d := by
  have he : d*(2*p.1)+shiftBit p.2 b = shiftBit a b := by rw [← h]; unfold shiftBit; ring
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  dsimp only [divisionStep]
  split
  · exact ⟨he,by assumption⟩
  · rename_i hge
    have hge' : d ≤ shiftBit p.2 b := Nat.le_of_not_gt hge
    have he' : d*(2*p.1+1)+(shiftBit p.2 b-d) = shiftBit a b := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_sub_of_le hge']
      exact he
    exact ⟨he',by unfold shiftBit at *; omega⟩

private theorem div_fold (d : ℕ) (L : List Bool) (a : ℕ) (p : ℕ × ℕ)
    (h : d*p.1+p.2 = a) (hr : p.2 < d) :
    let q := L.foldl (divisionStep d) p
    d*q.1+q.2 = L.foldl shiftBit a ∧ q.2 < d := by
  induction L generalizing a p with
  | nil => exact ⟨h,hr⟩
  | cons b L ih =>
    have hh := div_invariant d a p b h hr
    exact ih _ _ hh.1 hh.2

def divide (x d : ℕ) : ℕ × ℕ :=
  writeDigits (divisionStep d) x x.size (0,0)

theorem divide_spec (x d : ℕ) (hd : 0 < d) : divide x d = (x/d,x%d) := by
  unfold divide
  rw [writeDigits_spec]
  let q := (encode x.size x).foldl (divisionStep d) (0,0)
  have he := div_fold d (encode x.size x) 0 (0,0) (by simp) hd
  change d*q.1+q.2 = decode (encode x.size x) ∧ q.2 < d at he
  rw [decode_encode (Nat.lt_size_self x)] at he
  change q = _
  apply Prod.ext
  · rw [← he.1,Nat.mul_add_div hd,Nat.div_eq_of_lt he.2,Nat.add_zero]
  · rw [← he.1,Nat.mul_add_mod,Nat.mod_eq_of_lt he.2]

theorem divide_step_words {W d a : ℕ} (p : ℕ × ℕ) (b : Bool)
    (h : d*p.1+p.2 = a) (hr : p.2 < d)
    (hd : d < 2^W) (ha : a < 2^W) :
    shiftBit p.2 b < 2^(W+1) ∧ 2*p.1+1 < 2^(W+1) := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hp : p.1 ≤ a := by
    have h₀ := Nat.le_mul_of_pos_left p.1 (by omega : 0 < d)
    omega
  rw [pow_succ]
  unfold shiftBit
  omega

def multiplyStep (x p : ℕ) (b : Bool) : ℕ :=
  2*p + (if b then x else 0)

private theorem multiply_fold (x : ℕ) (L : List Bool) (a : ℕ) :
    L.foldl (multiplyStep x) (x*a) = x*L.foldl shiftBit a := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]
    have he : multiplyStep x (x*a) b = x * shiftBit a b := by
      cases b
      · simp [multiplyStep,shiftBit,Bool.toNat]; ring
      · simp [multiplyStep,shiftBit,Bool.toNat]; ring
    rw [he,ih]

def multiply (x y : ℕ) : ℕ := writeDigits (multiplyStep x) y y.size 0

theorem multiply_spec (x y : ℕ) : multiply x y = x*y := by
  rw [multiply,writeDigits_spec,← Nat.mul_zero x,multiply_fold]
  change x * decode (encode y.size y) = _
  rw [decode_encode (Nat.lt_size_self y)]

theorem multiply_words {W x a : ℕ} (hx : x < 2^W) (ha : a < 2^W) :
    multiply x a < 2^(2*W) := by
  rw [multiply_spec,two_mul,pow_add]
  exact (Nat.mul_le_mul_right a hx.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left ha (Nat.two_pow_pos W))

end Grid.LogGraph.Tape
