import ExtraSites
import ExtraMaps
import HideRows

namespace Andreev.Two.Affine

open Finset

abbrev AllSites (X U : Type) := X ⊕ U ⊕ U

variable {F X U J E : Type} [Field F] [Fintype X] [DecidableEq F]

def finiteSites (x : X ↪ F) : X ↪ Option F :=
  ⟨fun i => some (x i),fun _ _ h => x.injective (Option.some.inj h)⟩

def allSites (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ) :
    AllSites X U ↪ Option F :=
  finiteSites ⟨sites x a ξ,sites_injective (a := a) hξ h⟩

def mark (x : X ↪ F) (ξ : F) (i : X) :=
  decide (∃ v, 1 / x i = x v ∨ 1 / x i = ξ * x v)

theorem marked (x : X ↪ F) (ξ : F) (i : X) : multiplier ξ (mark x ξ i) = mu x ξ i := by
  simp [multiplier,mark,mu]

def keep (x : X ↪ F) (z : Option F) (w : F) : F :=
  if ∃ i, z = some (x i) then w else 0

variable [Fintype U] [Fintype J] [Fintype E] [DecidableEq X]

noncomputable def weights (x : X ↪ F) (a : U ↪ X) (ξ : F) (r : J → Reflection F)
    (w : X → J → F) (e : E → F) (b : U → E → F) : AllSites X U → Family J E → F
  | .inl i, .inl j => keep x ((r j).act (some (x i))) (w i j)
  | .inl i, .inr (.inl p) =>
      ∑ u, if a u = i ∧ p = (false, mark x ξ (a u)) then 1 else 0
  | .inr (.inl u), .inr (.inl p) => if p = (true,mark x ξ (a u)) then 1 else 0
  | .inr (.inr u), .inr (.inr k) => keep x (some (e k - ξ * x (a u))) (b u k)
  | _, _ => 0

noncomputable def extended (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0)
    (h : Separate x ξ) (r : J → Reflection F) (w : X → J → F)
    (e : E → F) (b : U → E → F) :=
  neighbors (allSites x a ξ hξ h) (maps r ξ hξ e) (weights x a ξ r w e b)

def visible (v : AllSites X U → F) (i : X) := v (.inl i)

def added (x : X ↪ F) (a : U ↪ X) (ξ : F) (e : E → F) (b : U → E → F)
    (f : X → F) (u : U) : F :=
  ∑ k, b u k * siteValue (finiteSites x) f (some (e k - ξ * x (a u)))

theorem keep_eq (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ)
    (z : Option F) (w : F) (v : AllSites X U → F) :
    keep x z w * siteValue (allSites x a ξ hξ h) v z =
      w * siteValue (finiteSites x) (visible v) z := by
  unfold keep
  split
  · next hz =>
    obtain ⟨i,rfl⟩ := hz
    exact congrArg (fun y => w*y) ((siteValue_at (allSites x a ξ hξ h) v (.inl i)).trans
      (siteValue_at (finiteSites x) (visible v) i).symm)
  · next hz =>
    push_neg at hz
    rw [zero_mul,siteValue_off (finiteSites x) (visible v) hz,mul_zero]

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.allSites
#print axioms Andreev.Two.Affine.marked
#print axioms Andreev.Two.Affine.extended
#print axioms Andreev.Two.Affine.keep_eq
