import OddClock
import OddSignals
import GuardTime

namespace Andreev.OddPack

open Andreev.Bit

noncomputable def recordIndex (d : ℕ) := Numbering.ofEquiv (recordEquiv d)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}
  {a b : ∀ i, SiteRecord (d i)} {m : I → Bool}

theorem Clock.recordSize (h : Clock x f g) : SizeTime x (fun i => recordIndex (d i)) := by
  have slots := (h.layout.depth.div (WordTime.fixed x (marks 64))).add (WordTime.fixed x (marks 1))
  have exp := (WordTime.fixed x (marks 8)).mul slots
  have cap := (WordTime.fixed x (marks 256)).mul h.layout.blocks
  refine ((WordTime.fixed x (marks 2)).cappedPow exp cap).congr (fun _ => rfl) ?_
  intro i
  apply congrArg marks
  have le : 2^(8 * packSlots (d i)) ≤ 256 * 2^d i := by
    rw [show (256:ℕ) = 2^8 by decide, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold packSlots
    omega
  exact min_eq_right (le.trans (Nat.le_succ _))

theorem Clock.codeTime (h : Clock x f g)
    (arg : ValueTime x (fun i => recordIndex (d i)) a) :
    ValueTime x f (fun i => code (a i)) :=
  h.ops.natCast (n := fun i => ((recordEquiv (d i)).symm (a i)).val) arg

theorem Clock.bitTime (h : Clock x f g) (bit : WordTime x (fun i => [m i])) :
    ValueTime x f (fun i => ((m i).toNat : F i)) := by
  refine (ValueTime.cond bit h.ops.one h.ops.zero).congr (fun _ => rfl) ?_
  intro i
  cases he : m i <;> simp [Bool.toNat, he]

theorem Clock.bundleTime (h : Clock x f g)
    (left : ValueTime x (fun i => recordIndex (d i)) a)
    (right : ValueTime x (fun i => recordIndex (d i)) b)
    (bit : WordTime x (fun i => [m i])) :
    ValueTime x f (fun i => bundle (a i) (b i) (m i)) := by
  have slots := (h.layout.depth.div (WordTime.fixed x (marks 64))).add (WordTime.fixed x (marks 1))
  have two := h.ops.add h.ops.one h.ops.one
  have shift := h.ops.pow two ((WordTime.fixed x (marks 8)).mul slots)
  have last := h.ops.pow two ((WordTime.fixed x (marks 16)).mul slots)
  simpa only [bundle_formula, one_add_one_eq_two, packSlots] using
    h.ops.add (h.ops.add (h.codeTime left) (h.ops.mul shift (h.codeTime right)))
      (h.ops.mul last (h.bitTime bit))

#print axioms Clock.recordSize
#print axioms Clock.codeTime
#print axioms Clock.bitTime
#print axioms Clock.bundleTime

end Andreev.OddPack
