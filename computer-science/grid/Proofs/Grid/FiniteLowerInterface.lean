import Grid.FiniteLowerFrame
import Grid.FiniteCore

/-! Initial and final register layouts for a compiled first-order
program. The surrounding input head and accumulated output are framed. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun

def startStack (k : ℕ) {α : Type} (d : Data α) (x : α) : Memory (k+2) :=
  Memory.write (fun _ => []) 0 (encode d x)

def endStack (k : ℕ) {α : Type} (d : Data α) (x : α) : Memory (k+2) :=
  Memory.write (fun _ => []) 1 (encode d x)

structure Implementation {α β : Type} [a : Data α] [b : Data β] (f : α → β) where
  extra : ℕ
  code : Block (extra+2) Unit
  factor : ℕ
  exponent : ℕ
  runs : ∀ (x : α) (h : Head) (out : List Bool), ∃ n ≤ factor*(width x+1)^exponent,
    code.Run n ⟨h,startStack extra a x,out⟩ () ⟨h,endStack extra b (f x),out⟩

abbrev SumImplementation := Implementation (fun z : ℕ × ℕ => z.1+z.2)
abbrev DiffImplementation := Implementation (fun z : ℕ × ℕ => z.1-z.2)
abbrev LessImplementation := Implementation (fun z : ℕ × ℕ => decide (z.1 ≤ z.2))

structure Arithmetic where
  plus : SumImplementation
  minus : DiffImplementation
  less : LessImplementation

end Grid.FiniteLower
