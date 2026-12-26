import Grid.FixedCheckVerifier

/-! A fixed finite program and a polynomial deadline. Invalid inputs
are tested by the same program and have no positive witness. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

def target (row full : Bool) (x : Bits) : Prop :=
  if row then Languages.budget true full x else Languages.positiveBudget full x

def Certified (L : Bits → Prop) : Prop :=
  ∃ p : Code (Bits × Bits) Bool, p.safe ∧ ∃ K d : ℕ, ∀ x : Bits,
    (L x ↔ ∃ w : Bits, w.length ≤ cap x.length ∧ (p.exec (x,w)).1 = true) ∧
    ∀ w : Bits, w.length ≤ cap x.length →
      cap x.length + (p.exec (x,w)).2 ≤ K*(x.length+1)^d

theorem deadline (p : Code (Bits × Bits) Bool) (K d : ℕ)
    (h : ∀ y, (p.exec y).2 ≤ K*(width y + 1)^d) :
    ∃ C e : ℕ, ∀ x w : Bits, w.length ≤ cap x.length →
      cap x.length+(p.exec (x,w)).2 ≤ C*(x.length+1)^e := by
  have hc : Poly cap := BudgetRun.bound_cert_cap BudgetRun.bound_first
  have hg : Poly (fun M => 2*M+2*cap M+1) :=
    BudgetRun.bound_add (BudgetRun.bound_add
      (BudgetRun.bound_mul (BudgetRun.bound_const 2) BudgetRun.bound_first)
      (BudgetRun.bound_mul (BudgetRun.bound_const 2) hc)) (BudgetRun.bound_const 1)
  obtain ⟨C,e,he⟩ := BudgetRun.bound_add hc
    (BudgetRun.bound_mul (BudgetRun.bound_const K) (BudgetRun.bound_pow d hg))
  refine ⟨C,e,fun x w hw => ?_⟩
  have hh : width (x,w)+1 ≤ 2*x.length+2*cap x.length+1 := by
    simp only [pair_width,bits_width]; omega
  exact (Nat.add_le_add_left ((h _).trans (Nat.mul_le_mul_left K
    (Nat.pow_le_pow_left hh d))) _).trans (he x.length 0)

theorem certifies (row full : Bool) (hr : Realized (reader row)) :
    Certified (target row full) := by
  obtain ⟨p,hp,K,d,h⟩ := (program_code row full hr).polynomial
  obtain ⟨C,e,he⟩ := deadline p K d (fun x => (Nat.le_add_left _ _).trans (h x).2)
  refine ⟨p,hp,C,e,fun x => ⟨?_,he x⟩⟩
  have hw (w : Bits) := (h (x,w)).1
  cases row
  · simp only [hw,rect_eqv]
    exact Languages.positive_exact full x
  · simp only [hw,row_eqv]
    exact runRow_exact full x

end Grid.FixedCheck
