import Mathlib.FieldTheory.Finite.Basic

namespace Andreev.SixCheck

open scoped BigOperators

/-- Polynomial coordinates with the constant coefficient in the low bit. -/
def fval {K : Type*} [Field K] (a : K) (m : ℕ) : K :=
  ∑ i in Finset.range 10, if m.testBit i then a^i else 0

def kval {K : Type*} [Field K] (a b : K) (m : ℕ) : K :=
  fval a (m%1024) + b*fval a (m/1024)

def xt (a : Nat) : Nat :=
  if a < 512 then 2 * a else (2 * a - 1024) ^^^ 9

def fmLoop : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 0 then 0
    else
      let tail := fmLoop n (xt a) (b / 2)
      if b % 2 = 0 then tail else a ^^^ tail

def fm (a b : Nat) : Nat := fmLoop 10 a b

def pair (a b : Nat) : Nat := a + 1024 * b

def km (x y : Nat) : Nat :=
  let a := x % 1024
  let b := x / 1024
  let c := y % 1024
  let d := y / 1024
  let ac := fm a c
  let bd := fm b d
  pair (ac ^^^ fm bd 128) (fm (a ^^^ b) (c ^^^ d) ^^^ ac)

end Andreev.SixCheck
