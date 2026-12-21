import OddWeights
import ReadPanel

namespace Andreev.OddPack

open Andreev.Bit

theorem private_digit {F : Type} [Field F] {s d : ℕ} (big : 2*s < 2^d)
    (x : Fin s → Bool) (f : Place s d → F) (hx : ∀ i, f (.inl i) = ((x i).toNat : F))
    (a : PackSite d) : privateValue f a = ((privateInput x a).toNat : F) := by
  classical
  have inRange (i : Fin s) : i.val < 2^d := by
    have := i.isLt
    omega
  by_cases hit : ∃ i : Fin s, rootSite d i.val = a
  · obtain ⟨i, rfl⟩ := hit
    rw [privateInput_at big, privateValue, Finset.sum_eq_single i]
    · simpa only [if_pos rfl] using hx i
    · intro j _ ne
      apply if_neg
      intro eq
      have same := @rootSite_injective d ⟨j.val, inRange j⟩ ⟨i.val, inRange i⟩ eq
      exact ne (Fin.ext (congrArg (fun k : Fin (2^d) => k.val) same))
    · simp
  · have misses (i : Fin s) : rootSite d i.val ≠ a := fun eq => hit ⟨i, eq⟩
    have bit : privateInput x a = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i, eq, _⟩ := (truthBit_iff _).mp yes
      exact misses i eq
    simp [privateValue, bit, misses]

theorem cast_bit_injective {F : Type} [Field F] :
    Function.Injective (fun b : Bool => (b.toNat : F)) := by
  intro b c eq
  cases b <;> cases c <;> simp_all [Bool.toNat]

end Andreev.OddPack

#print axioms Andreev.OddPack.private_digit
#print axioms Andreev.OddPack.cast_bit_injective
