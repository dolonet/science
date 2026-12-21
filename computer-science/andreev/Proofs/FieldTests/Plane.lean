import Lines
import Grid
import Bridge

namespace DG285.Plane
open Polynomial
noncomputable section

/-- D.1, over a supplied tower. The set L is parametrized by F × F. -/
structure Tower (F K : Type) [Field F] [Fintype F] [Field K] where
  emb : F →+* K
  σ : K →+* K
  pow : ∀ x, σ x = x ^ Fintype.card F
  fix : ∀ x, σ (emb x) = emb x
  ω : K
  moving : σ ω ≠ ω
  square : σ (σ ω) = ω
  γ : K
  outside : σ (σ γ) ≠ γ

variable {F K : Type} [Field F] [Fintype F] [Field K]
namespace Tower
variable (t : Tower F K)

def pt (a b : F) : K := t.emb a + t.ω * t.emb b

def pair (u v : F) : K := t.emb u + t.γ * t.emb v

def Fits (p : K[X]) (u v : F → F → F) : Prop :=
  ∀ a b, p.eval (t.pt a b) = t.pair (u a b) (v a b)

end Tower
end
end DG285.Plane
