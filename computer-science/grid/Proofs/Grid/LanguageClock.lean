import Grid.DirectRow
import Grid.DirectoryCost
import Grid.BudgetRunEdgePolynomial

/-! Source languages have a single fixed machine and a single
polynomial clock. No machine, instruction or exponent can be
chosen anew for a particular input. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
abbrev Language := List Bool → Prop
variable {q a : ℕ} {L : Language}


structure Source (q a : ℕ) (L : Language) where
  machine : ListedMachine q a
  zero : Fin a
  one : Fin a
  coefficient : ℕ
  degree : ℕ
  accepts : ∀ x, L x ↔ ∃ t ≤ clock coefficient degree x.length,
    machine.toMachine.acceptsAt (inputSymbols zero one x) t

def Source.time (S : Source q a L) (x : List Bool) :=
  clock S.coefficient S.degree x.length

def InNP (L : Language) := ∃ q a, Nonempty (Source q a L)

def InCoNP (L : Language) := InNP (fun x => ¬L x)

def InNL (L : Language) :=
  ∃ q a, ∃ M : LogGraph.Machine q a, ∀ x : List Bool, L x ↔ LogGraph.Accepts M x.get

def InP (L : Language) :=
  ∃ q a r, Nonempty (TimeCircuit.PolynomialDecider (q:=q) (a:=a) (r:=r) L)

theorem substitute (S : Source q a L) (A i : ℕ) :
    ∃ K d : ℕ, ∀ x : List Bool, A*(x.length+S.time x+1)^i ≤ K*(x.length+1)^d := by
  have hc : HasBound (fun n _ => clock S.coefficient S.degree n) :=
    bound_mul (bound_const _) (bound_pow _ (bound_add bound_first (bound_const _)))
  obtain ⟨K,d,h⟩ := bound_mul (bound_const A)
    (bound_pow i (bound_add (bound_add bound_first hc) (bound_const 1)))
  exact ⟨K,d,fun x => by simpa only [Nat.add_zero] using h x.length 0⟩

end Grid.Languages
