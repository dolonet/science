import Grid
import Gates
import Sign
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace Andreev.Network

open DG285.Gates

structure Net (W G I : Type) where
  left : G → W
  right : G → W
  dest : G → W
  allowed : W → Bool → Prop
  input : I → W

variable {W G I : Type}

def Net.Valid (N : Net W G I) (x : W → Bool) : Prop :=
  (∀ w, N.allowed w (x w)) ∧ ∀ g, x (N.dest g) = nand (x (N.left g)) (x (N.right g))

def Compiled {n s : ℕ} (c : DG285.Grid.Circuit n s) : Prop :=
  ∃ (W G : Type) (_ : Fintype W) (_ : Fintype G) (N : Net W G (Fin n)),
    Fintype.card W + Fintype.card G ≤ 100 * (s + 1) ∧
    ∃ e : {x // N.Valid x} ≃ {b // DG285.Grid.accepted c b},
      ∀ x i, (e x).val i = x.val (N.input i)

/-- A coloring extends the Boolean wires. The four private vertices are
ordered a, b, c, d as in the diagram. -/
abbrev Vert (W G : Type) := Fin 3 ⊕ W ⊕ (G × Fin 4)

def bit (x : Bool) : ZMod 3 := if x then 1 else 0

def localPass (x y z a b c d : ZMod 3) : Prop :=
  a ≠ 2 ∧ b ≠ 0 ∧ c ≠ 1 ∧ y ≠ c ∧ c ≠ b ∧ b ≠ y ∧
  b ≠ a ∧ a ≠ d ∧ d ≠ b ∧ z ≠ a ∧ d ≠ x

def Proper (N : Net W G I) (f : Vert W G → ZMod 3) : Prop :=
  (∀ i : Fin 3, f (.inl i) = (i.val : ZMod 3)) ∧
  (∀ w, ∃ b, f (.inr (.inl w)) = bit b ∧ N.allowed w b) ∧
  ∀ g, localPass (f (.inr (.inl (N.left g)))) (f (.inr (.inl (N.right g))))
    (f (.inr (.inl (N.dest g)))) (f (.inr (.inr (g,0)))) (f (.inr (.inr (g,1))))
    (f (.inr (.inr (g,2)))) (f (.inr (.inr (g,3))))

end Andreev.Network
