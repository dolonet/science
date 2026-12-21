import OddPrivate
import OddSeparate
import FieldAxis
import OddSplit

namespace Andreev.OddPack

open Andreev.Two.Affine Andreev.Bit

structure Layout (F : Type) [Field F] (p s d : ℕ) where
  H : ℕ
  T : ℕ
  θ : F
  fit : s ≤ 2^d
  size : 2^d = H*T
  hH : 0 < H
  hT : 0 < T
  small : T ≤ H
  room : 32*start H < p
  digits : 2^(16 * packSlots d + 1) ≤ p
  axis : Axis T θ

variable {F : Type} [Field F] {s d p : ℕ} [CharP F p]

def Layout.embed (g : Layout F p s d) : Place s d ↪ F :=
  ⟨address g.H g.θ,address_injective g.axis g.hH g.size g.small g.room g.fit⟩

theorem Layout.separate (g : Layout F p s d) : Separate g.embed (-2) :=
  separate_coords g.axis g.room g.embed (address_coords g.hH g.θ)

theorem Layout.neg_two (g : Layout F p s d) : (-2 : F) ≠ 0 := by
  have room := g.room
  have := g.hH
  unfold start at room
  exact neg_two_ne (p := p) (by omega)

theorem layout_exists [Fintype F] [Fact p.Prime] {a : ℕ}
    (mode : a = 1 ∨ a = 2) (card : Fintype.card F = p^a)
    (room : 2^65 * 2^d ≤ p^a) (fit : s ≤ 2^d) :
    Nonempty (Layout F p s d) := by
  obtain ⟨size,pos,small,one,big,bits⟩ := odd_split mode room
  let b := if a = 1 then d else (d+1)/2
  have enough : 2^(d-b) = 1 ∨ p < Fintype.card F := by
    rcases mode with ha|ha
    · exact Or.inl (one ha)
    · right
      rw [card,ha,pow_two]
      have hp := (Fact.out : p.Prime).one_lt
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp (by omega : 0 < p)
  obtain ⟨θ,axis⟩ := field_axis (F := F) (p := p) enough
  refine ⟨⟨2^b,2^(d-b),θ,fit,size.symm,by positivity,pos,small,?_,?_,axis⟩⟩
  · have hb : 0 < 2^b := by positivity
    change 2^32 * 2^b ≤ p at big
    unfold start
    omega
  · refine (Nat.pow_le_pow_right (by decide : 0 < 2) bits).trans ?_
    rw [add_comm, pow_add]
    exact big

#print axioms Layout.separate
#print axioms Layout.neg_two
#print axioms layout_exists

end Andreev.OddPack
