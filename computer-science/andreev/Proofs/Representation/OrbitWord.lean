import CubicFiber
import Mathlib.Data.Fintype.Option

namespace Andreev.Word

open Andreev.CubicFiber
noncomputable section

variable {K : Type} [Field K]

open scoped Classical

def turn (a : K) : Option K → Option K
  | none => some 0
  | some x => if x = a then none else some (tau a x)

def step (c : K) (b : Bool) := turn (if b then c else 1)

def walk (c : K) : List Bool → Option K → Option K
  | [] => id
  | b :: w => step c b ∘ walk c w

def point (v : K × K) : Option K :=
  if v.2 = 0 then none else some (v.1 / v.2)

def move {R : Type} [CommRing R] (a : R) (v : R × R) : R × R :=
  (a^2 * v.2, a * v.2 - v.1)

def rise {R : Type} [CommRing R] (u : R) (v : R × R) : R × R :=
  (u^2 * v.1, v.2 + (u^2 - u) * v.1)

def block {R : Type} [CommRing R] (u : R) (b : Bool) (v : R × R) : R × R :=
  if b then move 1 (rise u v) else rise u v

def bits {R : Type} [CommRing R] (u : R) : List Bool → R × R
  | [] => (0, 1)
  | b :: w => block u b (bits u w)

def encode : List Bool → List Bool
  | [] => []
  | b :: w => (if b then [false] else []) ++ [false,true,true] ++ encode w

def cross {R : Type} [CommRing R] (v w : R × R) : R := v.1 * w.2 - w.1 * v.2

end
end Andreev.Word
