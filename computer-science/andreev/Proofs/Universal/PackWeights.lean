import PackPoints
import AffineTarget

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}

noncomputable def privateValue (f : PackPoint s d → F) (a : PackSite d) : F :=
  ∑ j : Fin s, if rootSite d j.val = a then f (.inl j) else 0

namespace BitFrame

noncomputable def translate (e : BitFrame F m) (d : ℕ) (b : Bool) : Reflection F :=
  slide (e.alpha ^ (if b then d+7 else d+6))

noncomputable def oldWeight (e : BitFrame F m) : PackPoint s d → Bool → F
  | .inl _, _ => 0
  | .inr (.inl _), b => if b then 0 else e.alpha^(16 * packSlots d)
  | .inr (.inr _), b => if b then 1 else 0

noncomputable def childWeight (e : BitFrame F m) (a : PackSite d) (c : ChildOffset) : F :=
  (if c = childOffset a false then 1 else 0) +
  (if c = childOffset a true then e.alpha^(8 * packSlots d) else 0)

noncomputable def reads [DecidableEq F] (e : BitFrame F m) (x : PackPoint s d ↪ F) :
    (PackPoint s d → F) →ₗ[F] (PackPoint s d → F) :=
  targetMap x (blockPoint s d) e.alpha (e.translate d) e.oldWeight (e.offset d) e.childWeight

theorem reads_input [DecidableEq F] (e : BitFrame F m) (x : PackPoint s d ↪ F)
    (f : PackPoint s d → F) (j : Fin s) : e.reads x f (.inl j) = 0 := by
  rw [reads, targetMap_inactive _ _ _ _ _ _ _ _ _ (by intros; simp [blockPoint])]
  exact neighbors_vanish _ _ _ _ (fun b => by cases b <;> rfl) _

end BitFrame

#print axioms BitFrame.reads_input

end Andreev.Bit
