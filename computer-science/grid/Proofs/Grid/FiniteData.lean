import Grid.BudgetRunPolynomial
import Grid.CircuitRunSize

/-! A closed set of register types. Their sizes count binary digits,
list cells and constructors. There is no function-valued register. -/
namespace Grid.FiniteProgram

class inductive Data : Type → Type 1
  | num : Data ℕ
  | bit : Data Bool
  | pair {α β : Type} (dα : Data α) (dβ : Data β) : Data (α × β)
  | seq {α : Type} (dα : Data α) : Data (List α)
  | opt {α : Type} (dα : Data α) : Data (Option α)

attribute [instance] Data.num Data.bit
instance {α β} [d : Data α] [e : Data β] : Data (α × β) := .pair d e
instance {α} [d : Data α] : Data (List α) := .seq d
instance {α} [d : Data α] : Data (Option α) := .opt d

def width : {α : Type} → [Data α] → α → ℕ
  | _, .num, x => CircuitRun.binarySize x
  | _, .bit, _ => 1
  | _, .pair u v, p => @width _ u p.1 + @width _ v p.2
  | _, .seq u, l => (l.map (fun x => @width _ u x + 1)).sum
  | _, .opt _, none => 0
  | _, .opt u, some x => @width _ u x + 1

variable {α β : Type} [Data α] [Data β]

@[simp] theorem num_width (n : ℕ) : width n = n.size := CircuitRun.binarySize_spec _
@[simp] theorem bit_width (x : Bool) : width x = 1 := rfl
@[simp] theorem pair_width (a : α) (b : β) : width (a,b) = width a + width b := rfl
@[simp] theorem none_width : width (none : Option α) = 0 := rfl
@[simp] theorem some_width (x : α) : width (some x) = width x + 1 := rfl
@[simp] theorem nil_width : width ([] : List α) = 0 := rfl
@[simp] theorem cons_width (x : α) (l : List α) :
    width (x::l) = width x+1+width l := by
  change ((width x+1) :: (l.map (fun a => width a+1))).sum = _
  rw [List.sum_cons]
  rfl

theorem length_le (l : List α) : l.length ≤ width l := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih => rw [cons_width,List.length_cons]; omega

@[simp] theorem bits_width (l : List Bool) : width l = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [cons_width,bit_width,ih,List.length_cons]; omega

end Grid.FiniteProgram
