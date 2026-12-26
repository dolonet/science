import Grid.FiniteAdderArithmetic
import Grid.GreedyRunWordSize

/-! Digit-word invariants for trimming high zeroes and for equality
with the canonical number representation used by the compiler. -/
namespace Grid.FiniteAdder
open Pipeline.Binary
open GreedyRun.Increment (Canonical proper_size)

def trimHigh : List Bool → List Bool
  | [] => []
  | false::rest => trimHigh rest
  | true::rest => true::rest

theorem trimHigh_length (w : List Bool) : (trimHigh w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [trimHigh,List.length_cons] <;> omega

theorem trimHigh_value (w : List Bool) : value (trimHigh w).reverse = value w.reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [trimHigh,ih,List.reverse_cons,value_append,value_cons,Bool.toNat_false,value_nil,
        Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    · rfl

theorem append_true_canonical (w : List Bool) : Canonical (w++[true]) := by
  induction w with
  | nil => exact ⟨True.intro,fun _ => rfl⟩
  | cons b w ih =>
    refine ⟨ih,?_⟩
    intro H
    change w++[true] = [] at H
    have he := congrArg List.length H
    simp at he

theorem trimHigh_proper (w : List Bool) : Canonical (trimHigh w).reverse := by
  induction w with
  | nil => exact True.intro
  | cons b w ih =>
    cases b
    · exact ih
    · simp only [trimHigh,List.reverse_cons]
      exact append_true_canonical w.reverse

theorem recover_word (w : List Bool) :
    (List.finRange w.length).map (fun i => (value w).testBit i.val) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : (value (b::w))/2 = value w := by
      have hb := toNat_bound b
      rw [value_cons]
      omega
    have hb : (value (b::w)).testBit 0 = b := by
      rw [Nat.testBit_zero,value_cons]
      have h' : (b.toNat+2*value w)%2 = b.toNat := by
        have := toNat_bound b
        omega
      rw [h']
      cases b <;> rfl
    rw [List.length_cons,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    simp only [Fin.val_zero,Fin.val_succ,Function.comp_def,hb,Nat.testBit_succ,h,ih]

theorem canonical_word (w : List Bool) (H : Canonical w) :
    BudgetVerify.checkedDigits (value w) = w := by
  rw [BudgetVerify.checkedDigits,BudgetVerify.binaryWidth_eq,← proper_size H]
  exact recover_word w

theorem checkedDigits_value (n : ℕ) : value (BudgetVerify.checkedDigits n) = n := by
  have E (l : List Bool) : Pipeline.little l = value l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [Pipeline.little,value_cons,ih,Nat.add_comm]
  rw [BudgetVerify.checkedDigits_eq,← E]
  exact Pipeline.little_budget n

theorem trimHigh_word (w : List Bool) :
    (trimHigh w).reverse = BudgetVerify.checkedDigits (value w.reverse) := by
  rw [← trimHigh_value w,canonical_word _ (trimHigh_proper w)]

end Grid.FiniteAdder
