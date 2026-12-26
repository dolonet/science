import Grid.IsolationVectors
import Grid.Dictionary

/-! Pure-white searches accept the empty image. Use translation invariance alone,
without the extra rejection condition in the original Grid.Invariant. -/
namespace Grid.White
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def Stable (X B T : Finset G) : Prop :=
  ∀ E ∈ table X ∅ B T, ∀ z, shift E z ⊆ X → shift E z ∈ table X ∅ B T

def Separated (B T : Finset G) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (shift B u) (shift B v)

end Grid.White
