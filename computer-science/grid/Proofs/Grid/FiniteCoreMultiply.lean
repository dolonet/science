import Grid.FiniteCoreList

/-! Digit lookup and multiplication need only list loops, comparison
and addition. The growth estimate holds for every accumulator. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]
namespace Core

open BudgetVerify Pipeline

theorem read_bit : Core (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  apply ((index.comp (fst.digits.pair snd)).orDefault (const false)).congr
  rintro ⟨n,i⟩
  simp only [checkedDigits,binaryWidth_eq,List.get?_map]
  by_cases h : i < binaryWidth n
  · rw [List.get?_eq_get (show i < (List.finRange (binaryWidth n)).length by simpa using h),List.get_finRange]
    rfl
  · rw [List.get?_eq_none.mpr (by simpa using Nat.le_of_not_lt h)]
    rw [binaryWidth_eq] at h
    have ht := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt h))
    rw [Nat.testBit_eq_false_of_lt ht]; rfl

theorem twice_width (n : ℕ) : width (n+n) ≤ width n + 1 := by
  simp only [num_width]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.lt_size_self n
  omega

theorem sum_width (n m : ℕ) : width (n+m) ≤ width n + width m + 1 := by
  simp only [num_width]; exact arithmetic_size .plus n m

def accumulateProduct (p : (ℕ × ℕ) × Bool × ℕ) :=
  (p.2.2+p.2.2) + (if p.2.1 then p.1.1 else 0)

theorem product_inc : Increments accumulateProduct 2 1 := by
  rintro ⟨n,m⟩ b a
  have hh := twice_width a
  have h := sum_width (a+a) (if b then n else 0)
  have he : width (if b then n else 0) ≤ width n := by
    cases b
    · exact Nat.zero_le _
    · exact le_rfl
  simp only [accumulateProduct,pair_width,bit_width,pow_one]
  omega

theorem multiplied (n m : ℕ) (l : List Bool) :
    l.foldr (fun b s => accumulateProduct ((n,m),b,s)) 0 = n*little l := by
  induction l with
  | nil => simp [little]
  | cons b l ih =>
    rw [List.foldr_cons,ih,little]
    cases b <;> simp only [accumulateProduct,Bool.false_eq_true,if_false,if_true,
      Bool.toNat_false,Bool.toNat_true] <;> ring

theorem multiply : Core (fun x : ℕ × ℕ => x.1*x.2) := by
  have hv : Core accumulateProduct :=
    (snd.right.add snd.right).add (snd.left.branch fst.left (const 0))
  apply (snd.digits.foldr (const 0) hv product_inc).congr
  rintro ⟨n,m⟩
  simp only [multiplied,checkedDigits_eq,little_budget]

end Core
end Grid.FiniteProgram
