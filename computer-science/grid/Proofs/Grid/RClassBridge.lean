import Grid.LanguageClock
import Grid.FiniteSyntax

/-! The two source-machine interfaces take a finite realized verifier.
Witness existence is bounded by an explicit polynomial in input length. -/
namespace Grid.RClass

def DecisionBridge : Prop :=
  ∀ {f : List Bool × List Bool → Bool}, FiniteProgram.Realized f →
    Languages.InP (fun x => f (x,[]) = true)

def WitnessBridge : Prop :=
  ∀ {f : List Bool × List Bool → Bool} (K d : ℕ), FiniteProgram.Realized f →
    Languages.InNP (fun x => ∃ w : List Bool, w.length ≤ K*(x.length+1)^d ∧ f (x,w) = true)

end Grid.RClass
