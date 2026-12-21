import CityFrame
import ClockOutputs
import ComparatorGate

namespace Andreev.Direct

abbrev Packet (d : ℕ) (F : Type) := Position d → Bool → F
abbrev Source (d : ℕ) := Bool × Position d × Bool

variable {F A : Type} [Field F] [LinearOrder A] {d : ℕ}

def sourceValue (p q : Packet d F) (s : Source d) :=
  if s.1 then q s.2.1 s.2.2 else p s.2.1 s.2.2

def stepRead (hd : 0 < d) (t : ℕ) (i : Position d) (b : Bool) : List (Source d) :=
  let u := lowSite hd t i
  let v := highSite hd t i
  if levelAt d t < groupAt d t then
    if i = u then
      if b then [(false,v,false), (true,u,false)] else [(true,v,false)]
    else
      if b then [(true,u,true), (false,u,false), (true,u,false)]
      else [(false,u,false), (false,v,false), (true,u,false)]
  else if b then [] else [(false,i,false)]

def stepTest (e : A ↪ F) (hd : 0 < d) (t : ℕ) (i : Position d) (b : Bool) (x y : F) : Prop :=
  if levelAt d t < groupAt d t then
    if i = lowSite hd t i then
      if b then x = 0 ∨ y = 0 else ∃ a c, x = e a ∧ y = e c ∧ a ≤ c
    else
      if b then x = 0 ∧ y = 0 else x = y
  else if b then x = 0 else x = y

def stepPass (e : A ↪ F) (hd : 0 < d) (t : ℕ) (p q : Packet d F)
    (i : Position d) (b : Bool) : Prop :=
  stepTest e hd t i b (q i b) (((stepRead hd t i b).map (sourceValue p q)).sum)

def sourcePlace (a b : TimeIndex d) (s : Source d) : Place d :=
  (if s.1 then b else a, s.2)

theorem copy_pass (e : A ↪ F) (hd : 0 < d) (t : ℕ) (p q : Packet d F)
    (off : ¬ levelAt d t < groupAt d t) (i : Position d) :
    (∀ b, stepPass e hd t p q i b) ↔ q i false = p i false ∧ q i true = 0 := by
  simp [stepPass,stepTest,stepRead,off,sourceValue,Bool.forall_bool]

#print axioms copy_pass

end Andreev.Direct
