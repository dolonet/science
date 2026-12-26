import Grid.FiniteSyntax
import Grid.GreedyRunStackRun

/-! A shared stack alphabet for compiled values. Each value is one
balanced bracketed tree. The only leaves within a natural-number word
are canonical little-endian digits. The physical interface represents
each stack symbol by two bits. -/
namespace Grid.FiniteLower
open FiniteProgram

inductive Symbol
  | openTree | closeTree | zero | one
  deriving DecidableEq, BEq, Repr

def Symbol.digit : Bool → Symbol
  | false => .zero
  | true => .one

def Symbol.bits : Symbol → List Bool
  | .openTree => [false,false]
  | .closeTree => [false,true]
  | .zero => [true,false]
  | .one => [true,true]

def Symbol.ofPair : Bool → Bool → Symbol
  | false,false => .openTree
  | false,true => .closeTree
  | true,false => .zero
  | true,true => .one

def encodeBits : List Symbol → List Bool
  | [] => []
  | s::t => s.bits ++ encodeBits t

theorem encodeBits_length (s : List Symbol) : (encodeBits s).length = 2*s.length := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [encodeBits,List.length_append,List.length_cons,ih]
    cases a <;> simp [Symbol.bits] <;> omega

def ofBits : List Bool → Option (List Symbol)
  | [] => some []
  | a::b::t => (ofBits t).map (fun s => Symbol.ofPair a b::s)
  | [_] => none

theorem ofBits_encode (s : List Symbol) : ofBits (encodeBits s) = some s := by
  induction s with
  | nil => rfl
  | cons a t ih => cases a <;> simp [encodeBits,Symbol.bits,ofBits,Symbol.ofPair,ih]

def enclose (xs : List Symbol) : List Symbol := .openTree::xs++[.closeTree]

def encode : {α : Type} → Data α → α → List Symbol
  | _,.num,n => enclose ((BudgetVerify.checkedDigits n).map Symbol.digit)
  | _,.bit,b => enclose [Symbol.digit b]
  | _,.pair d e,(x,y) => enclose (encode d x ++ encode e y)
  | _,.seq d,xs => enclose (xs.bind (encode d))
  | _,.opt _,none => enclose []
  | _,.opt d,some x => enclose (encode d x)

@[simp] theorem enclose_length (xs : List Symbol) : (enclose xs).length = xs.length+2 := by
  simp [enclose]

@[simp] theorem encode_number_length (n : ℕ) : (encode .num n).length = n.size+2 := by
  simp [encode,BudgetVerify.checkedDigits,BudgetVerify.binaryWidth_eq]

def coefficient : {α : Type} → Data α → ℕ
  | _,.num => 3
  | _,.bit => 3
  | _,.pair d e => coefficient d + coefficient e + 2
  | _,.seq d => coefficient d + 2
  | _,.opt d => coefficient d + 2

theorem lower_length {α : Type} (d : Data α) (x : α) : @width α d x+1 ≤ (encode d x).length := by
  induction d with
  | num => simp
  | bit => cases x <;> decide
  | pair d e hd he =>
    obtain ⟨x,y⟩ := x
    have H := hd x
    have H' := he y
    simp only [width,encode,enclose_length,List.length_append]
    omega
  | seq d h =>
    have len (xs : List _) :
        (xs.map (fun x => @width _ d x+1)).sum ≤ (xs.bind (encode d)).length := by
      induction xs with
      | nil => simp [List.bind]
      | cons x xs ih =>
        simpa only [List.bind,List.join_cons,List.map_cons,List.sum_cons,List.length_append]
          using Nat.add_le_add (h x) ih
    simp only [width,encode,enclose_length]
    have H := len x
    omega
  | opt d h =>
    cases x with
    | none => simp [width,encode]
    | some x =>
      have H := h x
      simp only [width,encode,enclose_length]
      omega

theorem upper_length {α : Type} (d : Data α) (x : α) :
    (encode d x).length ≤ coefficient d * (@width α d x+1) := by
  induction d with
  | num => simp [coefficient,Nat.mul_succ,Nat.mul_comm 3]; omega
  | bit => cases x <;> decide
  | pair d e hd he =>
    obtain ⟨x,y⟩ := x
    have H := hd x
    have H' := he y
    simp only [width,encode,enclose_length,List.length_append,coefficient]
    have A := Nat.mul_le_mul_left (coefficient d) (show @width _ d x+1 ≤ @width _ d x+@width _ e y+1 by omega)
    have B := Nat.mul_le_mul_left (coefficient e) (show @width _ e y+1 ≤ @width _ d x+@width _ e y+1 by omega)
    have C := Nat.mul_le_mul_left 2 (show 1 ≤ @width _ d x+@width _ e y+1 by omega)
    rw [Nat.add_mul,Nat.add_mul]
    omega
  | seq d h =>
    have len (xs : List _) :
        (xs.bind (encode d)).length ≤ coefficient d * (xs.map (fun x => @width _ d x+1)).sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.bind,List.join_cons,List.map_cons,List.sum_cons,List.length_append,Nat.mul_add]
        exact Nat.add_le_add (by simpa only [Nat.mul_add] using h x) ih
    simp only [encode,enclose_length,coefficient,width,Nat.add_mul,Nat.mul_succ]
    have H := len x
    omega
  | opt d h =>
    cases x with
    | none => simp [width,encode,coefficient]
    | some x =>
      simp only [encode,enclose_length,width,coefficient,Nat.add_mul,Nat.mul_succ]
      have H := h x
      simp only [Nat.mul_succ] at H
      omega

end Grid.FiniteLower
