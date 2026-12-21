import OddClock
import GuardTime

namespace Andreev.OddPack

open Andreev.Bit

def bitsWide (a d : ℕ) : ℕ := if a = 1 then d else (d + 1) / 2

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  {f : ∀ i, Numbering (F i)} {s d p a : I → ℕ} [∀ i, Fact (p i).Prime]

theorem extent_time (l : LayoutTime x s d) (field : FieldTime x f)
    (base : WordTime x (fun i => marks (p i)))
    (mode : ∀ i, a i = 1 ∨ a i = 2)
    (card : ∀ i, Fintype.card (F i) = p i ^ a i) :
    WordTime x (fun i => marks (2 ^ bitsWide (a i) (d i))) ∧
    WordTime x (fun i => marks (2 ^ (d i - bitsWide (a i) (d i)))) := by
  have order : WordTime x (fun i => marks (Fintype.card (F i))) :=
    WordTime.congr field.size (fun _ => rfl) (fun i => congrArg marks (f i).size_card)
  have one := WordTime.fixed x (marks 1)
  have two := WordTime.fixed x (marks 2)
  have ceilHalf := (l.depth.add one).div two
  have widthBits : WordTime x (fun i => marks (bitsWide (a i) (d i))) := by
    refine ((base.lt order).cond ceilHalf l.depth).congr (fun _ => rfl) ?_
    intro i
    rcases mode i with ha | ha
    · simp [card i, bitsWide, ha]
    · have hp : 1 < p i := (Fact.out : (p i).Prime).one_lt
      have hlt : p i < p i ^ 2 := by
        simpa only [one_mul, pow_two] using Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < p i)
      simp [card i, bitsWide, ha, hlt]
  have twoPow {e : I → ℕ} (exponent : WordTime x (fun i => marks (e i)))
      (le : ∀ i, e i ≤ d i) : WordTime x (fun i => marks (2 ^ e i)) := by
    refine (two.cappedPow exponent l.blocks).congr (fun _ => rfl) ?_
    intro i
    exact congrArg marks (min_eq_right
      ((Nat.pow_le_pow_right (by decide) (le i)).trans (Nat.le_succ _)))
  refine ⟨twoPow widthBits ?_, twoPow (l.depth.sub widthBits) (fun _ => Nat.sub_le ..)⟩
  intro i
  unfold bitsWide
  split <;> omega

#print axioms Andreev.OddPack.extent_time

end Andreev.OddPack
