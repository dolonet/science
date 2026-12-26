import Grid.SingleChain

/-! Initial symbols and accepting loops on the single tape. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

variable {S Γ A : Type} [FiniteCode S] [FiniteCode Γ] [FiniteCode A]

namespace System
variable (M : System S Γ A)

def load (f : Bool → Γ) (x : List Bool) (z : ℤ) :=
  if 0 ≤ z then ((x.get? z.toNat).map f).getD M.blank else M.blank

def startOn (f : Bool → Γ) (x : List Bool) : Snapshot S Γ :=
  ⟨M.start,0,M.load f x⟩

def symbol (f : Bool → Γ) (b : Bool) := code Γ (f b)

theorem load_eq (f : Bool → Γ) (x : List Bool) :
    M.listed.toMachine.initial (x.map (symbol f)) = (M.startOn f x).fin := by
  have he : initialTape (code Γ M.blank) (x.map (symbol f)) =
      (fun z => code Γ (M.load f x z)) := by
    funext z
    simp only [initialTape,load,List.get?_map]
    split <;> cases x.get? z.toNat <;> rfl
  change Config.mk _ _ (initialTape (code Γ M.blank) _) = _
  rw [he]; rfl

theorem input_eq (f : Bool → Γ) (x : List Bool) (t : ℕ) :
    M.listed.toMachine.acceptsAt (x.map (symbol f)) t ↔ M.accepts t (M.startOn f x) := by
  rw [accepts_iff,load_eq,accepts_eq]

theorem symbols_eq (f : Bool → Γ) (x : List Bool) :
    inputSymbols (symbol f false) (symbol f true) x = x.map (symbol f) := by
  exact congrArg (fun g => List.map g x) (show
    (fun b => if b then symbol f true else symbol f false) = symbol f from
      funext (by intro b; cases b <;> rfl))

theorem stutters (c : A) (h : ∀ t, M.run M.accept t c = ⟨M.accept,t,.stay⟩) :
    M.listed.toMachine.acceptingLoops := by
  intro t
  refine ⟨M.table.symm (M.accept,(code Γ).symm t,c),?_⟩
  rw [command]
  simp only [instruction,h,Equiv.apply_symm_apply]; rfl

end System
end Grid.SingleTape
