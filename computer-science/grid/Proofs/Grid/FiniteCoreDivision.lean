import Grid.FiniteCoreMultiply

/-! Binary division with a simultaneous quotient and remainder. The
test of a zero divisor uses the natural-number convention (0,n). -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]
namespace Core

open BudgetVerify Pipeline

def shift (a : ℕ) (b : Bool) := a+a+b.toNat

theorem shift_code {a : α → ℕ} {b : α → Bool} (ha : Core a) (hb : Core b) :
    Core (fun x => shift (a x) (b x)) := by
  apply ((ha.add ha).add (hb.branch (const 1) (const 0))).congr
  intro x; unfold shift; cases b x <;> rfl

theorem shift_size (a : ℕ) (b : Bool) : width (shift a b) ≤ width a+1 := by
  simp only [num_width,shift]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.lt_size_self a
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

abbrev Window := (ℕ × ℕ) × Bool × ℕ × ℕ

def divideStep (p : Window) : ℕ × ℕ :=
  let v := shift p.2.2.2 p.2.1
  if p.1.2 ≤ v then (shift p.2.2.1 true, v-p.1.2)
  else (shift p.2.2.1 false,v)

theorem divide_step : Core divideStep := by
  have hv : Core (fun p : Window => shift p.2.2.2 p.2.1) :=
    shift_code snd.right.right snd.left
  apply ((fst.right.le hv).branch
    ((shift_code snd.right.left (const true)).pair (hv.sub fst.right))
    ((shift_code snd.right.left (const false)).pair hv)).congr
  intro p; simp only [divideStep,decide_eq_true_eq]

theorem divide_inc : Increments divideStep 2 0 := by
  rintro ⟨n,d⟩ b ⟨q,r⟩
  have hr := shift_size r b
  have he : width (shift r b - d) ≤ width (shift r b) := by
    simp only [num_width]; exact Nat.size_le_size (Nat.sub_le ..)
  simp only [divideStep,pair_width,pow_zero,mul_one]
  split <;> rw [pair_width]
  · have := shift_size q true; omega
  · have := shift_size q false; omega

def division (x : ℕ × ℕ) (l : List Bool) :=
  l.foldr (fun b s => divideStep (x,b,s)) (0,0)

theorem division_spec (n d : ℕ) (hd : 0 < d) (l : List Bool) :
    (division (n,d) l).1*d + (division (n,d) l).2 = little l ∧
      (division (n,d) l).2 < d := by
  induction l with
  | nil => exact ⟨by simp [division,little],hd⟩
  | cons b l ih =>
    let q := (division (n,d) l).1
    let r := (division (n,d) l).2
    have hh : q*d+r = little l ∧ r < d := ih
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    change (divideStep ((n,d),b,q,r)).1*d + (divideStep ((n,d),b,q,r)).2 = _ ∧
      (divideStep ((n,d),b,q,r)).2 < d
    simp only [divideStep,shift,little]
    split <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.add_mul,Nat.one_mul,Nat.zero_mul]
      <;> omega

theorem division_code : Core (fun x : ℕ × ℕ => (x.1/x.2,x.1%x.2)) := by
  have hh := fst.digits.foldr (const (0,0)) divide_step divide_inc
  apply ((snd.eqNum (const 0)).branch ((const 0).pair fst) hh).congr
  rintro ⟨n,d⟩
  simp only [decide_eq_true_eq]
  by_cases hd : d = 0
  · simp [hd]
  rw [if_neg hd]
  obtain ⟨he,hr⟩ := division_spec n d (Nat.pos_of_ne_zero hd) (checkedDigits n)
  rw [checkedDigits_eq,little_budget] at he
  rw [checkedDigits_eq] at hr ⊢
  let z := division (n,d) (MatchCost.budgetWord n)
  change z.1*d+z.2 = n at he
  change z.2 < d at hr
  change z = _
  have hq : n/d = z.1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have hx := Nat.mod_add_div n d
  rw [hq,Nat.mul_comm] at hx
  exact Prod.ext hq.symm (show z.2 = n%d from by omega)

end Core
end Grid.FiniteProgram
