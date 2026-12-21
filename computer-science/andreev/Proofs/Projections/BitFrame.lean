import ScalarBits
import Mathlib.FieldTheory.PrimitiveElement

namespace Andreev.Bit

open DG29.TraceControls

structure BitFrame (F : Type) [Field F] [Algebra Bit F] (m : ℕ) where
  alpha : F
  coord : F ≃ₗ[Bit] (Fin m → Bit)
  power : ∀ i j : Fin m, coord (alpha ^ i.val) j = if j = i then 1 else 0

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

noncomputable def put (e : BitFrame F m) (l : ℕ) {n : ℕ} (a : Fin n → Bit) : F :=
  ∑ i : Fin n, a i • e.alpha ^ (l + i.val)

noncomputable def word (e : BitFrame F m) (n v : ℕ) : F :=
  e.put 0 (fun i : Fin n => scalarBit (v.testBit i.val))

theorem alpha_ne_zero (e : BitFrame F m) (h : 2 ≤ m) : e.alpha ≠ 0 := by
  intro zero
  have one := e.power ⟨1,h⟩ ⟨1,h⟩
  simp [zero] at one

end BitFrame

#print axioms BitFrame.alpha_ne_zero

end Andreev.Bit
