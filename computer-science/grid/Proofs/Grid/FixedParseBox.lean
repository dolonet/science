import Grid.FiniteCollection
import Grid.FixedCheckVerifier

/-! Check the exact shape of a rectangular truth table with finite
instructions. Any repeated doubling is clocked by the table length.
The product of side values is compared as a binary integer. -/
namespace Grid.FixedParse
open FiniteProgram FiniteProgram.Realized
open BudgetVerify

def exponent (rows : List Bool) := binaryWidth rows.length-1

private theorem exponent_le (rows : List Bool) : exponent rows ≤ rows.length := by
  unfold exponent
  rw [binaryWidth_eq]
  exact (Nat.sub_le ..).trans (BookTape.size_le_nat _)

theorem exponent_code : Realized exponent := by
  apply ((ident.len.digits.len).sub (const 1)).congr
  intro x
  simp [exponent,checkedDigits]

def limitedPower (rows : List Bool) :=
  (List.range rows.length).foldl (fun s i => if i+1 ≤ exponent rows then 2*s else s) 1

private theorem limitedPower_value (rows : List Bool) : limitedPower rows = 2^exponent rows := by
  have h (m : ℕ) : (List.range m).foldl (fun s i => if i+1 ≤ exponent rows then 2*s else s) 1 =
      (2:ℕ)^min m (exponent rows) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.foldl_append,ih]
      simp only [List.foldl_cons,List.foldl_nil]
      split
      · rename_i h
        rw [min_eq_left h,min_eq_left (by omega : m ≤ exponent rows),pow_succ,Nat.mul_comm]
      · rename_i h
        rw [min_eq_right (by omega : exponent rows ≤ m+1),min_eq_right (by omega : exponent rows ≤ m)]
  rw [limitedPower,h,min_eq_right (exponent_le rows)]

private theorem limitedPower_code : Realized limitedPower := by
  let v (p : List Bool × ℕ × ℕ) := if decide (p.2.1+1 ≤ exponent p.1) then 2*p.2.2 else p.2.2
  have hv : Realized v := ((snd.left.add (const 1)).le (exponent_code.comp fst)).branch
    ((const 2).mul snd.right) snd.right
  have hh : Increments v 1 0 := by
    intro x i s
    simp only [v,num_width,one_mul,pow_zero]
    split
    · apply Nat.size_le.mpr
      rw [pow_succ]
      have H := Nat.lt_size_self s
      omega
    · exact Nat.le_succ _
  simpa only [limitedPower,v,decide_eq_true_eq] using ident.rangeLen.fold (const 1) hv hh

def check (x : FixedCheck.RawBox) : Option FixedCheck.RawBox :=
  let n := exponent x.2.2
  if x.2.2.length = limitedPower x.2.2 ∧ x.1.prod = n ∧ ∀ a ∈ x.1, 0 < a then some x else none

theorem check_eq (x : FixedCheck.RawBox) : check x = (checkBox x.1 x.2.1 x.2.2).map FixedCheck.data := by
  obtain ⟨sides,budget,rows⟩ := x
  simp only [check,checkBox,limitedPower_value,exponent]
  split
  · rename_i h
    rw [dif_pos h.1,dif_pos ⟨h.2.1,h.2.2⟩]
    rfl
  · rename_i h
    split
    · rename_i he
      rw [dif_neg (fun h' => h ⟨he,h'.1,h'.2⟩)]
      rfl
    · rfl

theorem check_code : Realized check := by
  let r : FixedCheck.RawBox → List Bool := fun x => x.2.2
  have hr : Realized r := snd.right
  have h := (hr.len.eqNum (limitedPower_code.comp hr)).and
    ((fst.prod.eqNum (exponent_code.comp hr)).and (fst.all ((const 1).le snd)))
  apply (h.branch ident.wrap (const none)).congr
  intro x
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,check,r]
  rfl

end Grid.FixedParse
