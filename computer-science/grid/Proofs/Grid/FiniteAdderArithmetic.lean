import Grid.CookCostBorrow
import Grid.FiniteLowerEncoding

/-! The shared ripple uses Boolean addition or borrow on one pair of
digits at a time. The final flag is separate from the digit word. -/
namespace Grid.FiniteAdder
open Pipeline.Binary

inductive RippleKind
  | plus | minus

def RippleKind.step : RippleKind → Bool → Bool → Bool → Bool × Bool
  | .plus => digit
  | .minus => differenceDigit

structure RippleOutput where
  digits : List Bool
  flag : Bool

theorem tails_lt (a b : List Bool) (h : ¬ (a = [] ∧ b = [])) :
    a.tail.length+b.tail.length < a.length+b.length := by
  cases a <;> cases b <;> simp_all
  all_goals omega

def ripple (kind : RippleKind) (state : Bool) (a b : List Bool) : RippleOutput :=
  if _h : a = [] ∧ b = [] then ⟨[],state⟩
  else
    let d := kind.step (a.headD false) (b.headD false) state
    let out := ripple kind d.2 a.tail b.tail
    ⟨d.1::out.digits,out.flag⟩
termination_by a.length+b.length
decreasing_by exact tails_lt a b _h

theorem ripple_length (kind : RippleKind) (state : Bool) (a b : List Bool) :
    (ripple kind state a b).digits.length ≤ a.length+b.length := by
  by_cases h : a = [] ∧ b = []
  · rw [ripple,dif_pos h]
    exact Nat.zero_le _
  · rw [ripple,dif_neg h]
    have H := ripple_length kind (kind.step (a.headD false) (b.headD false) state).2 a.tail b.tail
    have H' := tails_lt a b h
    simp only [List.length_cons]
    omega
termination_by a.length+b.length
decreasing_by exact tails_lt a b h

theorem head_value (a : List Bool) : value a = (a.headD false).toNat+2*value a.tail :=
  by cases a <;> rfl

theorem add_value (state : Bool) (a b : List Bool) :
    let R := ripple .plus state a b
    value R.digits + 2^R.digits.length*R.flag.toNat = value a+value b+state.toNat := by
  by_cases h : a = [] ∧ b = []
  · obtain ⟨rfl,rfl⟩ := h
    rw [ripple,dif_pos (show ([] : List Bool) = [] ∧ ([] : List Bool) = [] from ⟨rfl,rfl⟩)]
    simp
  · let d := digit (a.headD false) (b.headD false) state
    let R := ripple .plus d.2 a.tail b.tail
    have H : value R.digits+2^R.digits.length*R.flag.toNat = value a.tail+value b.tail+d.2.toNat :=
      add_value d.2 a.tail b.tail
    have Hd := digit_correct (a.headD false) (b.headD false) state
    change d.1.toNat+2*d.2.toNat = _ at Hd
    rw [ripple,dif_neg h]
    change value (d.1::R.digits)+2^(d.1::R.digits).length*R.flag.toNat = _
    rw [value_cons,List.length_cons,pow_succ,Nat.mul_right_comm,head_value a,head_value b]
    omega
termination_by a.length+b.length
decreasing_by exact tails_lt a b h

theorem subtract_value (state : Bool) (a b : List Bool) :
    let R := ripple .minus state a b
    value R.digits + value b+state.toNat = value a+2^R.digits.length*R.flag.toNat := by
  by_cases h : a = [] ∧ b = []
  · obtain ⟨rfl,rfl⟩ := h
    rw [ripple,dif_pos (show ([] : List Bool) = [] ∧ ([] : List Bool) = [] from ⟨rfl,rfl⟩)]
    simp
  · let d := differenceDigit (a.headD false) (b.headD false) state
    let R := ripple .minus d.2 a.tail b.tail
    have H : value R.digits+value b.tail+d.2.toNat = value a.tail+2^R.digits.length*R.flag.toNat :=
      subtract_value d.2 a.tail b.tail
    have Hd := differenceDigit_correct (a.headD false) (b.headD false) state
    change d.1.toNat+_+_ = _+2*d.2.toNat at Hd
    rw [ripple,dif_neg h]
    change value (d.1::R.digits)+value b+state.toNat = value a+2^(d.1::R.digits).length*R.flag.toNat
    rw [value_cons,List.length_cons,pow_succ,Nat.mul_right_comm,head_value a,head_value b]
    omega
termination_by a.length+b.length
decreasing_by exact tails_lt a b h

theorem borrow_flag (a b : List Bool) :
    (ripple .minus false a b).flag = true ↔ value a < value b := by
  let R := ripple .minus false a b
  have H := subtract_value false a b
  change value R.digits+value b+0 = value a+2^R.digits.length*R.flag.toNat at H
  have hl := Pipeline.Binary.value_lt_pow R.digits
  change R.flag = true ↔ _
  cases hf : R.flag <;> simp [hf] at H ⊢ <;> omega

theorem minus_truncated (a b : List Bool) :
    value (if (ripple .minus false a b).flag then [] else (ripple .minus false a b).digits) =
      value a-value b := by
  let R := ripple .minus false a b
  have H := subtract_value false a b
  change value R.digits+value b+0 = value a+2^R.digits.length*R.flag.toNat at H
  change value (if R.flag then [] else R.digits) = _
  by_cases h : R.flag = true
  · have hb := (borrow_flag a b).mp h
    simp only [h,if_true,value_nil]
    exact (Nat.sub_eq_zero_of_le hb.le).symm
  · have h' := Bool.eq_false_of_not_eq_true h
    rw [h',Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at H
    simp only [h',Bool.false_eq_true,if_false]
    omega

theorem value_append (a b : List Bool) : value (a++b) = value a+2^a.length*value b := by
  induction a with
  | nil => simp
  | cons h a ih =>
    rw [List.cons_append,value_cons,value_cons,ih,List.length_cons,pow_succ,Nat.mul_right_comm]
    omega

theorem plus_completed (a b : List Bool) :
    let R := ripple .plus false a b
    value (R.digits ++ if R.flag then [true] else []) = value a+value b := by
  let R := ripple .plus false a b
  have hr : value (if R.flag then [true] else []) = R.flag.toNat := by cases R.flag <;> rfl
  change value (R.digits ++ if R.flag then [true] else []) = _
  rw [value_append,hr]
  exact (add_value false a b).trans (Nat.add_zero _)

end Grid.FiniteAdder
