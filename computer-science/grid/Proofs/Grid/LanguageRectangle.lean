import Grid.LanguageFrame

/-! A bit string of the full rectangular input format, on a row
of positive length in both the yes and no cases. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open BudgetVerify

def framed (S : Source q a L) (x : List Bool) := addSides (smallRow S x).value

def allowance (S : Source q a L) (x : List Bool) :=
  let r := smallRow S x
  r.visits + (rowMeter r.value).2 + (framed S x).length + 16*(r.value.length+1)^2

theorem framed_correct (S : Source q a L) (x : List Bool) :
    (∃ b, readRect (framed S x) = some b ∧ b.sides.length = 1) ∧
    ∀ full, L x ↔ budget false full (framed S x) := by
  obtain ⟨b,hb⟩ := row_format S x
  obtain ⟨he,h₁,_⟩ := prefix_correct hb
  refine ⟨⟨b,he,h₁⟩,fun full => (budget_correct S x full).trans ?_⟩
  simp only [budget,framed,if_true,Bool.false_eq_true,if_false,he,hb]

theorem framed_hard (h : InNP L) :
    ∃ q a, ∃ S : Source q a L, ∃ K d : ℕ, ∀ x : List Bool,
      allowance S x ≤ K*(x.length+1)^d ∧
      (∃ b, readRect (framed S x) = some b ∧ b.sides.length = 1) ∧
      ∀ full, L x ↔ budget false full (framed S x) := by
  obtain ⟨q,a,⟨S⟩⟩ := h
  obtain ⟨A,i,ha⟩ := budget_polynomial S
  have hp := bound_mul (bound_const A) (bound_pow i (bound_add bound_first (bound_const 1)))
  have ht := bound_pow 2 (bound_add hp (bound_const 1))
  have hr := bound_add (bound_mul (bound_const 3) hp) (bound_const 6)
  obtain ⟨K,d,hk⟩ := bound_add (bound_add
    (bound_add hp (bound_mul (bound_const 56) ht)) hr) (bound_mul (bound_const 16) ht)
  refine ⟨q,a,S,K,d,fun x => ⟨?_,framed_correct S x⟩⟩
  obtain ⟨b,hb⟩ := row_format S x
  have h₁ := (Nat.le_add_right ..).trans (ha x)
  have h₂ := (Nat.le_add_left ..).trans (ha x)
  have hh := Nat.pow_le_pow_left (Nat.add_le_add_right h₂ 1) 2
  have hm := (rowMeter_cost _).trans (Nat.mul_le_mul_left 56 hh)
  have hl := (prefix_correct hb).2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h₂) 6)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ hm) hl)
    (Nat.mul_le_mul_left 16 hh)).trans (hk x.length 0)

end Grid.Languages
