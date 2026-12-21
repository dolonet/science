import OddEmbedding
import OddShift
import AffineTarget

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] {s d p : ℕ}

noncomputable def privateValue (f : Place s d → F) (a : PackSite d) : F :=
  ∑ j : Fin s, if rootSite d j.val = a then f (.inl j) else 0

def privateWeight : Place s d → Unit → F
  | .inl _, _ => 0
  | .inr _, _ => 2^(16 * packSlots d)

def childWeight (H : ℕ) (u : PackSite d) (c : Offset) : F :=
  (if c = shiftIndex H u false then 1 else 0) +
  (if c = shiftIndex H u true then 2^(8 * packSlots d) else 0)

noncomputable def mirror (H : ℕ) (_ : Unit) : Reflection F :=
  slide (3*(start H : F) - 1)

variable [CharP F p] [DecidableEq F]

noncomputable def Layout.reads (g : Layout F p s d) : (Place s d → F) →ₗ[F] (Place s d → F) :=
  targetMap g.embed (block s d) (-2) (mirror g.H) privateWeight
    (offset g.H g.T g.θ) (childWeight g.H)

theorem Layout.reads_input (g : Layout F p s d) (f : Place s d → F) (j : Fin s) :
    g.reads f (.inl j) = 0 := by
  rw [reads, targetMap_inactive _ _ _ _ _ _ _ _ _ (by intros; simp [block])]
  exact neighbors_vanish _ _ _ _ (fun _ => rfl) _

#print axioms Layout.reads_input

end Andreev.OddPack
