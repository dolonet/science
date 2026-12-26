import Grid.FixedCheckRecord

/-! Compare the Boolean result for an entire list of rules. A failed
record length is rejected before the first term inspection. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

open Verifier Verifier.Loop Verifier.Gate
variable {n N : ℕ}
variable (b : Box) (e : Evidence (volume b.h) (2^volume b.h))

local notation "n₀" => volume b.h
local notation "N₀" => 2^volume b.h
local notation "Ev" => eval (Verifier.Loop.read (table b e))
local notation "Z" => view b e

theorem table_eq :
    Z.2.2.1.length = 2^volume b.h := b.full_rows

theorem body_eq (full : Bool) :
    body Z full = (b.check full e).1 := by
  have hb : decide (e.count ≤ Pipeline.little b.budget) =
      Ev (budgetOK b.budget.length (fun j => .budget j) e.count) := by
    apply Bool.eq_iff_iff.mpr
    rw [budget_spec,decide_eq_true_eq,← bit_budget_value]
    rfl
  change _ = (verifyIndexed b.h full b.budget.get b.rowBit e.get).1
  simp only [verifyIndexed,metered_eq,run,decide_eq_true e.bounded,Bool.true_and]
  change _ = Ev (program _ _ _ _ _ full)
  rw [body,program,band,band,records_eq,rules_eq,table_eq]
  refine congrArg₂ Bool.and hb (congrArg₂ Bool.and (every_eq _ (rule_eq b e full)) ?_)
  apply every_eq
  intro r
  rw [bsame]
  exact congrArg₂ BEq.beq (row_eq b r) (some_eq _ (fun a => hit_eq b e a r))

theorem check_eq (full : Bool) (bits : List Bool) :
    check full (load b bits) = checker b full bits := by
  let r := bits.length / stride (volume b.h)
  have he : records (load b bits) = r := by
    unfold records strideOf
    rw [volume_eq]
    rfl
  have hs : strideOf (load b bits) = stride (volume b.h) := by rw [strideOf,volume_eq]
  have hr : (load b bits).2.2.1.length = 2^volume b.h := b.full_rows
  have hx : (load b bits).2.2.2.length = bits.length := rfl
  rw [check,he,hs,hr,hx,checker,readEvidence]
  by_cases h : bits.length = r*stride (volume b.h) ∧ r ≤ 2^volume b.h
  · rw [dif_pos h,decide_eq_true h.1,decide_eq_true h.2,Bool.true_and,Bool.true_and]
    exact body_eq b ⟨r,h.2,bits,h.1⟩ full
  · rw [dif_neg h]
    apply Bool.eq_false_iff.mpr
    intro hx
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hx
    exact h ⟨hx.1,hx.2.1⟩

end Grid.FixedCheck
