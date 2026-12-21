import OddAxisTime
import OddExtentTime

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  {f : ∀ i, Numbering (F i)} {s d p a : I → ℕ}
  [∀ i, Fact (p i).Prime] [∀ i, CharP (F i) (p i)]

theorem layout_time (l : LayoutTime x s d) (field : FieldTime x f)
    (prime : WordTime x (fun i => marks (p i))) (mode : ∀ i, a i = 1 ∨ a i = 2)
    (card : ∀ i, Fintype.card (F i) = p i ^ a i)
    (room : ∀ i, 2^65 * 2^d i ≤ p i ^ a i) (fit : ∀ i, s i ≤ 2^d i) :
    ∃ g : ∀ i, Layout (F i) (p i) (s i) (d i), Clock x f g := by
  let b (i : I) := bitsWide (a i) (d i)
  let H (i : I) := 2 ^ b i
  let T (i : I) := 2 ^ (d i - b i)
  have cut (i : I) := odd_split (mode i) (room i)
  obtain ⟨width, height⟩ := extent_time l field prime mode card
  have enough (i : I) : T i = 1 ∨ p i < Fintype.card (F i) := by
    rcases mode i with ha|ha
    · exact Or.inl ((cut i).2.2.2.1 ha)
    · right
      rw [card, ha, pow_two]
      have hp := (Fact.out : (p i).Prime).one_lt
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp (by omega : 0 < p i)
  obtain ⟨θ, xt, axis⟩ := axis_time field prime height enough
  have wide (i : I) : 32 * start (H i) < p i := by
    have big : 2^32 * H i ≤ p i := (cut i).2.2.2.2.1
    have pos : 0 < H i := by change 0 < (2:ℕ) ^ b i; positivity
    unfold start
    omega
  have digits (i : I) : 2^(16 * packSlots (d i) + 1) ≤ p i := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (cut i).2.2.2.2.2).trans ?_
    rw [add_comm, pow_add]
    exact (cut i).2.2.2.2.1
  let g (i : I) : Layout (F i) (p i) (s i) (d i) :=
    ⟨H i,T i,θ i,fit i,(cut i).1.symm,by change 0 < (2:ℕ) ^ b i; positivity,
      (cut i).2.1,(cut i).2.2.1,wide i,digits i,axis i⟩
  exact ⟨g, field, l, width, height, xt⟩

#print axioms layout_time

end Andreev.OddPack
