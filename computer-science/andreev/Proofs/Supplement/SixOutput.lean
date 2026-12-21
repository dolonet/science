import SixGate
import SixRoots
import Mathlib.FieldTheory.Finite.GaloisField

namespace Andreev.SixCheck

open Polynomial

def lookup (f : ℕ → Bool) : Bool := f (2 + (f 0).toNat + 2*(f 1).toNat)

theorem lookup_response (x y : Bool) (u : Fin 64) :
    lookup (responseWord x y u).testBit = Six.gate u x y := by
  revert u y x
  decide

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def lowerSix (a b : K) (U : K[X]) (j : ℕ) : Bool :=
  @decide (digitTrace a (cZero a b U) j = 1) (Classical.propDecidable _)

theorem Answers.bit {a b : K} {x y : Bool} {u : Fin 64} {U : K[X]}
    (h : Answers a b x y u U) (j : ℕ) (hj : j < 6) :
    lowerSix a b U j = (responseWord x y u).testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [lowerSix,decide_eq_true_iff,h.1 ⟨j,hj⟩]
  change liftBit (wt (responseWord x y u) j) = (1 : K) ↔ _
  cases he : (responseWord x y u).testBit j <;> simp [wt, he]

theorem Answers.result {a b : K} {x y : Bool} {u : Fin 64} {U : K[X]}
    (h : Answers a b x y u U) : lookup (lowerSix a b U) = Six.gate u x y := by
  rw [← lookup_response,lookup,h.bit 0 (by decide),h.bit 1 (by decide)]
  apply h.bit
  generalize (responseWord x y u).testBit 0 = i
  generalize (responseWord x y u).testBit 1 = j
  cases i <;> cases j <;> decide

theorem Answers.skip_iff {a b : K} {x y : Bool} {u : Fin 64} {U : K[X]}
    (h : Answers a b x y u U) :
    externalCheck a b U (kval a b 273346) = 0 ↔ Six.skip u = false := by
  rw [← externalSite_skipped]
  change externalAt a b U 1179 = 0 ↔ _
  rw [h.2]
  cases Six.skip u <;> simp

def Passing (a b : K) (x y : Bool) (u : Fin 64) (z : Bool) (U : K[X]) : Prop :=
  SwitchPass a b z x y u U ∧ z = lookup (lowerSix a b U)

variable [Fintype K] (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
  (card : Fintype.card K = 2^20)

theorem gate_pass (x y : Bool) (u : Fin 64) (z : Bool) :
    (∃! U, Passing a b x y u z U) ↔ z = Six.gate u x y := by
  constructor
  · rintro ⟨U,⟨pass,eq⟩,_⟩
    exact eq.trans (switch_answers a b ha hb card z x y u U pass).result
  intro eq
  obtain ⟨U,pass,uniq⟩ := switch_unique a b ha hb card z x y u
  exact ⟨U,⟨pass,eq.trans (switch_answers a b ha hb card z x y u U pass).result.symm⟩,
    fun V h => uniq V h.1⟩

theorem gate_skipped (x y : Bool) (u : Fin 64) :
    (∃ U, Passing a b x y u (Six.gate u x y) U ∧
       externalCheck a b U (kval a b 273346) = 0) ↔ Six.skip u = false := by
  have e := (gate_pass a b ha hb card x y u _).mpr rfl
  constructor
  · rintro ⟨U,pass,h⟩
    exact (switch_answers a b ha hb card _ x y u U pass.1).skip_iff.mp h
  · intro h
    obtain ⟨U,pass,_⟩ := e
    exact ⟨U,pass,(switch_answers a b ha hb card _ x y u U pass.1).skip_iff.mpr h⟩

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem six_example :
    ∃ a b : GaloisField 2 20, a^10 = a^3+1 ∧ b^2+b = a^7 ∧
      (∀ x y u z, (∃! U, Passing a b x y u z U) ↔ z = Six.gate u x y) ∧
      ∀ f : Six.Gate,
        (∃ u, Six.gate u = f ∧ ∀ x y, ∃ U, Passing a b x y u (f x y) U ∧
           externalCheck a b U (kval a b 273346) = 0) ↔ f ≠ (fun x _ => x) := by
  have hK := GaloisField.card 2 20 (by decide)
  obtain ⟨c,d,hc,hd⟩ := exists_six_roots hK
  refine ⟨c,d,hc,hd,gate_pass c d hc hd hK,fun f => ?_⟩
  rw [← Six.skipped_check.1 f]
  constructor
  · rintro ⟨u,rfl,all⟩
    exact ⟨u,rfl,(gate_skipped c d hc hd hK false false u).mp (all false false)⟩
  · rintro ⟨u,rfl,h⟩
    exact ⟨u,rfl,fun x y => (gate_skipped c d hc hd hK x y u).mpr h⟩

#print axioms lookup_response
#print axioms Answers.bit
#print axioms Answers.result
#print axioms Answers.skip_iff
#print axioms gate_pass
#print axioms gate_skipped
#print axioms six_example

end Andreev.SixCheck
