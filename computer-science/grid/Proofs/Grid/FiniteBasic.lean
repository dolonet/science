import Grid.FiniteCompose

/-! Small instructions lifted to the common input register. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Realized
variable {f : α → β} {g : α → γ}

variable {a b : α → ℕ} {l : α → List β} {p q : α → Bool}

theorem cons (h : Realized f) (t : Realized l) : Realized (fun x => f x :: l x) :=
  comp (f:=fun x => (f x,l x)) (h:=fun y => y.1 :: y.2)
    ⟨.cons,trivial,fun _ => rfl⟩ (h.pair t)

theorem split (h : Realized l) : Realized (fun x => match l x with
    | [] => none | a::t => some (a,t)) := by
  have hh : Realized (fun z : List β => match z with | [] => none | a::t => some (a,t)) :=
    ⟨.uncons,trivial,fun y => by cases y <;> rfl⟩
  exact hh.comp h

theorem get (h : Realized l) (i : Realized a) :
    Realized (fun x => (l x).get? (a x)) :=
  comp (f:=fun x => (l x,a x)) (h:=fun y => y.1.get? y.2)
    ⟨.index,trivial,fun _ => rfl⟩ (h.pair i)

theorem len (h : Realized l) : Realized (fun x => (l x).length) :=
  comp (h:=@List.length β) ⟨.length,trivial,fun _ => rfl⟩ h

theorem wrap (h : Realized f) : Realized (fun x => some (f x)) :=
  comp (h:=@some β) ⟨.wrap,trivial,fun _ => rfl⟩ h

theorem orDefault {u : α → Option β} (h : Realized u) (hh : Realized f) :
    Realized (fun x => (u x).getD (f x)) := by
  apply (h.casesOpt hh snd).congr
  intro x; cases u x <;> rfl

theorem isSome {u : α → Option β} (h : Realized u) : Realized (fun x => (u x).isSome) := by
  apply (h.casesOpt (const false) (const true)).congr
  intro x; cases u x <;> rfl

theorem arith (op : Op) (h : Realized a) (hh : Realized b) :
    Realized (fun x => op.act (a x) (b x)) :=
  comp (f:=fun x => (a x,b x)) (h:=fun p => op.act p.1 p.2)
    ⟨.arithmetic op,trivial,fun _ => rfl⟩ (h.pair hh)

theorem add (h : Realized a) (hh : Realized b) : Realized (fun x => a x + b x) :=
  arith .plus h hh

theorem sub (h : Realized a) (hh : Realized b) : Realized (fun x => a x - b x) :=
  arith .minus h hh

theorem mul (h : Realized a) (hh : Realized b) : Realized (fun x => a x * b x) :=
  arith .times h hh

theorem div (h : Realized a) (hh : Realized b) : Realized (fun x => a x / b x) :=
  arith .quot h hh

theorem mod (h : Realized a) (hh : Realized b) : Realized (fun x => a x % b x) :=
  arith .rem h hh

theorem digits (h : Realized a) : Realized (fun x => BudgetVerify.checkedDigits (a x)) :=
  comp (h:=BudgetVerify.checkedDigits) ⟨.digits,trivial,fun _ => rfl⟩ h

theorem le (h : Realized a) (hh : Realized b) : Realized (fun x => decide (a x ≤ b x)) :=
  comp (f:=fun x => (a x,b x)) (h:=fun p => decide (p.1 ≤ p.2))
    ⟨.less,trivial,fun _ => rfl⟩ (h.pair hh)

theorem testBit (h : Realized a) (hh : Realized b) :
    Realized (fun x => (a x).testBit (b x)) :=
  comp (f:=fun x => (a x,b x)) (h:=fun p => p.1.testBit p.2)
    ⟨.readBit,trivial,fun _ => rfl⟩ (h.pair hh)

theorem and (h : Realized p) (hh : Realized q) : Realized (fun x => p x && q x) := by
  apply (h.branch hh (const false)).congr
  intro x; cases p x <;> rfl

theorem or (h : Realized p) (hh : Realized q) : Realized (fun x => p x || q x) := by
  apply (h.branch (const true) hh).congr
  intro x; cases p x <;> rfl

theorem not (h : Realized p) : Realized (fun x => !(p x)) := by
  apply (h.branch (const false) (const true)).congr
  intro x; cases p x <;> rfl

theorem eqNum (h : Realized a) (hh : Realized b) : Realized (fun x => decide (a x = b x)) := by
  apply ((h.le hh).and (hh.le h)).congr
  intro x; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq]; omega

end Realized
end Grid.FiniteProgram
