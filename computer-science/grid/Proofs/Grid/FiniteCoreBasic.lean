import Grid.FiniteCoreCompose

/-! Small instructions lifted to the common input register. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Core
variable {f : α → β} {g : α → γ}

variable {a b : α → ℕ} {l : α → List β} {p q : α → Bool}

theorem cons (h : Core f) (t : Core l) : Core (fun x => f x :: l x) :=
  comp (f:=fun x => (f x,l x)) (h:=fun y => y.1 :: y.2)
    ⟨.cons,trivial,trivial,fun _ => rfl⟩ (h.pair t)

theorem split (h : Core l) : Core (fun x => match l x with
    | [] => none | a::t => some (a,t)) := by
  have hh : Core (fun z : List β => match z with | [] => none | a::t => some (a,t)) :=
    ⟨.uncons,trivial,trivial,fun y => by cases y <;> rfl⟩
  exact hh.comp h

theorem wrap (h : Core f) : Core (fun x => some (f x)) :=
  comp (h:=@some β) ⟨.wrap,trivial,trivial,fun _ => rfl⟩ h

theorem orDefault {u : α → Option β} (h : Core u) (hh : Core f) :
    Core (fun x => (u x).getD (f x)) := by
  apply (h.casesOpt hh snd).congr
  intro x; cases u x <;> rfl

theorem isSome {u : α → Option β} (h : Core u) : Core (fun x => (u x).isSome) := by
  apply (h.casesOpt (const false) (const true)).congr
  intro x; cases u x <;> rfl

theorem add (h : Core a) (hh : Core b) : Core (fun x => a x + b x) :=
  comp (f:=fun x => (a x,b x)) (h:=fun p => p.1 + p.2)
    ⟨.arithmetic .plus,trivial,trivial,fun _ => rfl⟩ (h.pair hh)

theorem sub (h : Core a) (hh : Core b) : Core (fun x => a x - b x) :=
  comp (f:=fun x => (a x,b x)) (h:=fun p => p.1 - p.2)
    ⟨.arithmetic .minus,trivial,trivial,fun _ => rfl⟩ (h.pair hh)

theorem digits (h : Core a) : Core (fun x => BudgetVerify.checkedDigits (a x)) :=
  comp (h:=BudgetVerify.checkedDigits) ⟨.digits,trivial,trivial,fun _ => rfl⟩ h

theorem le (h : Core a) (hh : Core b) : Core (fun x => decide (a x ≤ b x)) :=
  comp (f:=fun x => (a x,b x)) (h:=fun p => decide (p.1 ≤ p.2))
    ⟨.less,trivial,trivial,fun _ => rfl⟩ (h.pair hh)

theorem and (h : Core p) (hh : Core q) : Core (fun x => p x && q x) := by
  apply (h.branch hh (const false)).congr
  intro x; cases p x <;> rfl

theorem or (h : Core p) (hh : Core q) : Core (fun x => p x || q x) := by
  apply (h.branch (const true) hh).congr
  intro x; cases p x <;> rfl

theorem not (h : Core p) : Core (fun x => !(p x)) := by
  apply (h.branch (const false) (const true)).congr
  intro x; cases p x <;> rfl

theorem eqNum (h : Core a) (hh : Core b) : Core (fun x => decide (a x = b x)) := by
  apply ((h.le hh).and (hh.le h)).congr
  intro x; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq]; omega

end Core
end Grid.FiniteProgram
