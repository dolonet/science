import Grid.SingleBridges
import Grid.RClass

/-! Single-tape recognition and one-axis minimization. The same InNP
predicate occurs in both parts of the completeness result. -/
namespace Grid.SingleTape
open Languages Recognize

theorem proposition17 (full : Bool) :
    InNP (positiveBudget full) ∧ FiniteLower.Port.OneAxisHard (positiveBudget full) :=
  RClass.proposition17 witness full

theorem oneSided {p q : ℕ} (hmin : min p q = 1) (hmax : 2 ≤ max p q) (k : Target) :
    InP (TargetLanguage (RectReader.signsAtMost p q) k) :=
  RClass.signed_inP decision hmin hmax k

theorem negative :
    FiniteLower.Port.NegativeHard ∧
      ∀ k : Target, InCoNP (TargetLanguage RectReader.anyWidth k) ∧
        InCoNP (TargetLanguage (RectReader.widthAtMost 3) k) ∧
        ∀ p q : ℕ, 2 ≤ min p q → InCoNP (TargetLanguage (RectReader.signsAtMost p q) k) :=
  ⟨FiniteLower.Port.coNP_hard,fun k =>
    ⟨RClass.arbitraryWidth witness k,RClass.widthThree witness k,
      fun _ _ h => RClass.signed_inCoNP witness h k⟩⟩

end Grid.SingleTape
