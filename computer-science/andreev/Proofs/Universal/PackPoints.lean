import BitFrame
import WrittenRoot
import ExtraSites

namespace Andreev.Bit

open DG29.TraceControls

/-- A private input, a block site, or a check attached to a private input. -/
abbrev PackPoint (s d : ℕ) := Fin s ⊕ PackSite d ⊕ Fin s
abbrev ChildOffset := Fin 64 × Bool × Bool

variable {s d : ℕ}

def blockPoint (s d : ℕ) : PackSite d ↪ PackPoint s d :=
  ⟨fun a => .inr (.inl a),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

def markPoint : PackPoint s d → PackSite d × Bool × Bool
  | .inl j => (rootSite d j.val, true, false)
  | .inr (.inl a) => (a, false, false)
  | .inr (.inr j) => (rootSite d j.val, true, true)

theorem markPoint_injective (big : 2*s < 2^d) :
    Function.Injective (markPoint (s := s) (d := d)) := by
  have data : Function.Injective (fun i : Fin s => rootSite d i.val) := by
    intro i j h
    have le : s ≤ 2^d := by omega
    have eq : Fin.castLE le i = Fin.castLE le j := rootSite_injective d h
    exact Fin.ext (congrArg (fun z : Fin (2^d) => z.val) eq)
  rintro (i | a | i) (j | b | j) eq <;> simp [markPoint] at eq ⊢
  · exact data eq
  · exact eq
  · exact data eq

def childOffset {d : ℕ} (a : PackSite d) (b : Bool) : ChildOffset :=
  (a.2,decide (2^d ≤ 2*a.1.val + b.toNat),b)

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

noncomputable def stamp (e : BitFrame F m) (a : PackSite d) (u v : Bool) : F :=
  e.alpha^(d+8) + e.word d a.1.val + e.alpha^d * e.word 6 a.2.val +
    scalarBit u • e.alpha^(d+6) + scalarBit v • e.alpha^(d+7)

noncomputable def address (e : BitFrame F m) (a : PackPoint s d) : F :=
  e.stamp (markPoint a).1 (markPoint a).2.1 (markPoint a).2.2

noncomputable def offset (e : BitFrame F m) (d : ℕ) (u : ChildOffset) : F :=
  (1 + e.alpha) * e.alpha^(d+8) +
    e.alpha^d * (e.word 6 ((u.1.val+1)%64) + e.alpha * e.word 6 u.1.val) +
    scalarBit u.2.1 • e.alpha^d + scalarBit u.2.2 • (1 : F)

end BitFrame

#print axioms markPoint_injective

end Andreev.Bit
