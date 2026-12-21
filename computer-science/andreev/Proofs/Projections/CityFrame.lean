import FrameDigits
import ClockPairs
import ShiftPath
import ExtraSites

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

abbrev TimeIndex (d : ℕ) := Fin (d^2+1)
abbrev Place (d : ℕ) := TimeIndex d × Position d × Bool

def physical {d : ℕ} (u : Place d) := rotated d u.1.val u.2.1.val

def Adjacent {d : ℕ} (u v : Place d) : Prop :=
  (u.1 = v.1 ∧ u ≠ v ∧ ∀ k : Fin d, k.val ≠ 0 → physical u k = physical v k) ∨
  ((v.1.val+1 = u.1.val ∨ (v.1.val = 0 ∧ u.1.val = 0)) ∧ v.2.2 = false ∧
    Shift (physical v) (physical u))

structure Tags (d r : ℕ) where
  tag : TimeIndex d ↪ Bits r
  zero : ∀ i : TimeIndex d, i.val = 0 → tag i = fun _ => false
  step : ∀ i j : TimeIndex d, j.val = i.val + 1 → Shift (tag i) (tag j)

theorem tags_exist {d r : ℕ} (size : d^2+1 ≤ 2^r) : Nonempty (Tags d r) := by
  obtain ⟨e,first,step⟩ := shift_path (fun _ => false) size
  exact ⟨e,first,step⟩

variable {F : Type} [Field F] [Algebra Bit F] {m d r : ℕ}

noncomputable def digits (e : BitFrame F m) (l : ℕ) (u : Bits d) :=
  e.put l (fun i => scalarBit (u i))

noncomputable def placeCode (e : BitFrame F m) (v : Bits d) (t : Bits r) (b : Bool) :=
  e.alpha^(d+r+1) + digits e 0 v + digits e d t + scalarBit b • e.alpha^(d+r)

noncomputable def siteCode (e : BitFrame F m) (s : Tags d r) (u : Place d) :=
  placeCode e (physical u) (s.tag u.1) u.2.2

#print axioms tags_exist
#print axioms placeCode
#print axioms siteCode

end Andreev.Direct
