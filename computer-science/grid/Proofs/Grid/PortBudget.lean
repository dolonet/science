import Grid.PortLanguage
import Grid.FixedMatchingResult

/-! A bit verifier with an explicit length limit for the witness. The
deadline includes the witness and is polynomial in the instance alone. -/
namespace Grid.FiniteLower.Port
open FiniteProgram ApproxRun

open BudgetRun Languages
open BudgetVerify (cap readRect)

theorem paired_bound (M : BitMachine) (K d : ℕ) :
    ∃ C e : ℕ, ∀ x w : Bits, w.length ≤ cap x.length →
      cap x.length + (M.run K d (paired (x,w))).2 ≤ C*(x.length+1)^e := by
  have hc : HasBound (fun n _ => cap n) := bound_cert_cap bound_first
  have hg : HasBound (fun m _ => 6*m+6*cap m+12+1) :=
    bound_add (bound_add (bound_add
      (bound_mul (bound_const 6) bound_first)
      (bound_mul (bound_const 6) hc)) (bound_const 12)) (bound_const 1)
  obtain ⟨C,e,he⟩ := bound_add hc
    (bound_add (bound_mul (bound_const K) (bound_pow d hg)) (bound_const 1))
  refine ⟨C,e,fun x w hw => ?_⟩
  have hh : (paired (x,w)).length+1 ≤ 6*x.length+6*cap x.length+12+1 := by
    rw [pair_size]; omega
  exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left K
    (Nat.pow_le_pow_left hh d)) 1) _).trans (he x.length 0)

def Verified (L : Language) : Prop :=
  ∃ (M : BitMachine) (K d C e : ℕ), ∀ x : Bits,
    (L x ↔ ∃ w : Bits, w.length ≤ cap x.length ∧
        (M.run K d (paired (x,w))).1 = some [true]) ∧
    ∀ w : Bits, w.length ≤ cap x.length →
      cap x.length + (M.run K d (paired (x,w))).2 ≤ C*(x.length+1)^e ∧
      ∃ b, (M.run K d (paired (x,w))).1 = some [b]

theorem budget_check (compiler : Compiler) (full : Bool) :
    Verified (positiveBudget full) := by
  obtain ⟨M,K,d,h⟩ := predicate compiler (FixedParse.verifier_code false full)
  obtain ⟨C,e,he⟩ := paired_bound M K d
  refine ⟨M,K,d,C,e,fun x => ⟨?_,fun w hw => ⟨he x w hw,_,h (x,w)⟩⟩⟩
  simp only [h,Option.some.injEq,List.cons.injEq,and_true,FixedCheck.rect_eqv]
  exact positive_exact full x

def OneAxisHard (L : Language) : Prop :=
  ∀ A : Language, InNP A → ∃ (M : BitMachine) (K d : ℕ), ∀ x : Bits,
    ∃ y, (M.run K d x).1 = some y ∧
      (∃ b, readRect y = some b ∧ b.sides.length = 1) ∧ (A x ↔ L y)

theorem budget_hard (compiler : Compiler) (full : Bool) :
    OneAxisHard (positiveBudget full) := by
  rintro A ⟨q,a,⟨S⟩⟩
  obtain ⟨M,K,d,h⟩ := strings compiler (FixedMatching.framed_code S)
  refine ⟨M,K,d,fun x => ⟨_,h x,?_⟩⟩
  exact ⟨(FixedMatching.one_axis S x).1,(FixedMatching.one_axis S x).2 full⟩

end Grid.FiniteLower.Port
