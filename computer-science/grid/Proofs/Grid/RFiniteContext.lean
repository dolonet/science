import Grid.RegisterSyntax
import Grid.FiniteRange

/-! A realized read-only file and auxiliary vector, together with a
bounded implementation of each statically selected scalar register. -/
namespace Grid.Register.RFinite
open FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

structure ContextBound (C : Context α) : Prop where
  input : Realized (fun x => (C x).input)
  vector : Realized (fun x => (C x).vector)
  slot : ∀ i, Bounded (fun x => (C x).slot i)

theorem ContextBound.comp {C : Context α} {f : β → α} (h : ContextBound C) (hf : Realized f) :
    ContextBound (fun x => C (f x)) :=
  ⟨h.input.comp hf,h.vector.comp hf,fun i => (h.slot i).comp hf⟩

theorem ContextBound.push {C : Context α} {v : α → ℕ} (h : ContextBound C) (hv : Bounded v) :
    ContextBound (fun x => (C x).push (v x)) := by
  refine ⟨h.input,h.vector,?_⟩
  intro i
  cases i with
  | zero => exact hv
  | succ i => exact h.slot i

theorem ContextBound.replace {C : Context α} {v : α → Bits} (h : ContextBound C) (hv : Realized v) :
    ContextBound (fun x => { C x with vector := v x }) := ⟨h.input,hv,h.slot⟩

theorem Bounded.congr {f g : α → ℕ} (h : Bounded f) (eq : ∀ x, f x = g x) :
    Bounded g := h.range.congr (fun x => congrArg List.range (eq x))

theorem Bounded.valuePolynomial {f : α → ℕ} (h : Bounded f) :
    ∃ K d : ℕ, ∀ x, f x ≤ K*(width x+1)^d := by
  obtain ⟨p,_,K,d,h⟩ := h.range.polynomial
  refine ⟨K,d,fun x => ?_⟩
  have H := length_le (List.range (f x))
  rw [List.length_range] at H
  exact H.trans ((Nat.le_add_right _ _).trans (h x).2)

theorem bit_code {f : α → Bits} {i : α → ℕ} (hf : Realized f) (hi : Realized i) :
    Realized (fun x => Register.bit (f x) (i x)) :=
  (hf.get hi).orDefault (const false)

theorem Bounded.boolean {f : α → Bool} (h : Realized f) : Bounded (fun x => (f x).toNat) :=
  (Bounded.const 1).of_le h.toNat (fun x => by cases f x <;> decide)

theorem op_bound (op : Register.Op) {f g : α → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => op.run (f x) (g x)) := by
  cases op with
  | plus => exact hf.add hg
  | minus => exact hf.of_le (hf.val.sub hg.val) (fun _ => Nat.sub_le ..)
  | times => exact hf.mul hg
  | quot => exact hf.of_le (hf.val.div hg.val) (fun _ => Nat.div_le_self ..)
  | rem => exact hf.of_le (hf.val.mod hg.val) (fun _ => Nat.mod_le ..)
  | eq => exact Bounded.boolean (hf.val.eqNum hg.val)
  | le => exact Bounded.boolean (hf.val.le hg.val)
  | lt =>
    apply Bounded.boolean
    apply (hg.val.le hf.val).not.congr
    intro x
    change (!decide (g x ≤ f x)) = decide (f x < g x)
    by_cases h : g x ≤ f x
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  | largest =>
    refine (hf.add hg).of_le ?_ (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
    apply ((hf.val.le hg.val).branch hg.val hf.val).congr
    intro x; simp [Register.Op.run,max_def]
  | smallest => exact hf.of_le (hf.val.min hg.val) (fun _ => min_le_left ..)

end Grid.Register.RFinite
