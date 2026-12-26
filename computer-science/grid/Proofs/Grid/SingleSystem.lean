import Grid.SingleHistory

/-! A finite instruction table for a named control and alphabet.
Unit choices give deterministic code. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

variable {S Γ A : Type}

structure Rule (S Γ : Type) where
  state : S
  write : Γ
  move : Motion

structure System (S Γ A : Type) where
  start : S
  blank : Γ
  accept : S
  run : S → Γ → A → Rule S Γ

structure Snapshot (S Γ : Type) where
  state : S
  head : ℤ
  tape : ℤ → Γ

namespace System

def next (M : System S Γ A) (s : Snapshot S Γ) (c : A) : Snapshot S Γ :=
  let v := M.run s.state (s.tape s.head) c
  ⟨v.state,s.head+v.move.delta,GreedyRun.Control.assign s.tape s.head v.write⟩

def accepts (M : System S Γ A) : ℕ → Snapshot S Γ → Prop
  | 0,s => s.state = M.accept
  | n+1,s => ∃ c, accepts M n (M.next s c)

end System

abbrev count (R : Type) [h : FiniteCode R] := h.count
abbrev code (R : Type) [h : FiniteCode R] : R ≃ Fin (count R) := h.code

variable [FiniteCode S] [FiniteCode Γ] [FiniteCode A]

def Snapshot.fin (s : Snapshot S Γ) : Config (count S) (count Γ) :=
  ⟨code S s.state,s.head,fun i => code Γ (s.tape i)⟩

namespace System
variable (M : System S Γ A)

abbrev Keys (S Γ A : Type) := S × Γ × A

def instruction (y : Keys S Γ A) : Instruction (count S) (count Γ) :=
  let z := M.run y.1 y.2.1 y.2.2
  ⟨code S y.1,code Γ y.2.1,code S z.state,code Γ z.write,z.move⟩

def instructions := List.ofFn (fun j => M.instruction ((code (Keys S Γ A)).symm j))

def listed : ListedMachine (count S) (count Γ) :=
  ⟨code S M.start,code S M.accept,code Γ M.blank,M.instructions⟩

abbrev index := Fin M.listed.instructions.length

def table : M.index ≃ Keys S Γ A :=
  (finCongr (show M.listed.instructions.length = count (Keys S Γ A) by
    simp [listed,instructions])).trans (code (Keys S Γ A)).symm

theorem entry (j : M.index) :
    M.listed.toMachine.commands j = M.instruction (M.table j) := by
  simp [ListedMachine.toMachine,listed,instructions,table]

theorem command (y : Keys S Γ A) :
    M.listed.toMachine.commands (M.table.symm y) = M.instruction y := by
  rw [entry,Equiv.apply_symm_apply]

end System
end Grid.SingleTape
