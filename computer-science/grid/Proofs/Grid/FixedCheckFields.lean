import Grid.FiniteSlice
import Grid.LanguagePositive

/-! Indexed addresses in the fixed verifier. Neither the rectangular
parameters nor the arity or record count change the program. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

abbrev Input := List ℕ × List Bool × List Bool × List Bool
abbrev Pair := ℕ × ℕ
def volumeOf (z : Input) := z.1.prod
def strideOf (z : Input) := stride (volumeOf z)
def records (z : Input) := z.2.2.2.length / strideOf z
def bounded (xs : List Bool) (n : ℕ) := (List.range xs.length).take n
def cells (z : Input) := bounded z.2.2.1 (volumeOf z)
def rules (z : Input) := bounded z.2.2.1 (records z)
def bit (xs : List Bool) (i : ℕ) := (xs.get? i).getD false
def atSlot (z : Input) (a i : ℕ) := bit z.2.2.2 (a*strideOf z+i)
def black (z : Input) (a i : ℕ) := atSlot z a i
def white (z : Input) (a i : ℕ) := atSlot z a (volumeOf z+i)
def shift (z : Input) (a : ℕ) (p : Pair) :=
  atSlot z a (2*volumeOf z+volumeOf z*p.1+p.2)

variable {z : α → Input} {a i : α → ℕ} {p : α → Pair}

theorem volume_code (hz : Realized z) : Realized (fun x => volumeOf (z x)) := hz.left.prod
theorem stride_code (hz : Realized z) : Realized (fun x => strideOf (z x)) :=
  ((const 2).mul (volume_code hz)).add ((volume_code hz).mul (volume_code hz))
theorem count_code (hz : Realized z) : Realized (fun x => records (z x)) :=
  hz.right.right.right.len.div (stride_code hz)
theorem cells_code (hz : Realized z) : Realized (fun x => cells (z x)) :=
  hz.right.right.left.rangeLen.take (volume_code hz)
theorem rules_code (hz : Realized z) : Realized (fun x => rules (z x)) :=
  hz.right.right.left.rangeLen.take (count_code hz)
theorem bit_code {l : α → List Bool} (hl : Realized l) (hi : Realized i) :
    Realized (fun x => bit (l x) (i x)) := (hl.get hi).orDefault (const false)
theorem slot_code (hz : Realized z) (ha : Realized a) (hi : Realized i) :
    Realized (fun x => atSlot (z x) (a x) (i x)) :=
  bit_code hz.right.right.right ((ha.mul (stride_code hz)).add hi)
theorem black_code (hz : Realized z) (ha : Realized a) (hi : Realized i) :
    Realized (fun x => black (z x) (a x) (i x)) := slot_code hz ha hi
theorem white_code (hz : Realized z) (ha : Realized a) (hi : Realized i) :
    Realized (fun x => white (z x) (a x) (i x)) :=
  slot_code hz ha ((volume_code hz).add hi)
theorem shift_code (hz : Realized z) (ha : Realized a) (hp : Realized p) :
    Realized (fun x => shift (z x) (a x) (p x)) :=
  slot_code hz ha ((((const 2).mul (volume_code hz)).add
    ((volume_code hz).mul hp.left)).add hp.right)

end Grid.FixedCheck
