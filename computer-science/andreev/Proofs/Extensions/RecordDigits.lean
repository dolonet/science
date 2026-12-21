import WidthCode
import SiteRecords

namespace Andreev.OddPack

open Andreev.Bit

def signalNumber (d : ℕ) := (placeNumber d).prod Numbering.bool

def readRecord (d : ℕ) (n : Fin (2 ^ (8 * packSlots d))) : SiteRecord d :=
  fun q b => digitBit n.val ((signalNumber d).rank (q, b)).val

private theorem signalNumber_size (d : ℕ) :
    (signalNumber d).size = 8 * packSlots d := by
  change packSlots d * 4 * 2 = 8 * packSlots d
  omega

private theorem readRecord_injective (d : ℕ) : Function.Injective (readRecord d) := by
  intro a b eq
  apply Fin.ext
  apply widthBits_inj a.isLt b.isLt
  unfold widthBits
  congr 1
  funext j
  let k : Fin (signalNumber d).size := Fin.cast (signalNumber_size d).symm j
  let p := (signalNumber d).elem k
  have rank : (signalNumber d).rank p = k := (signalNumber d).elem.symm_apply_apply k
  have digits := congrFun (congrFun eq p.1) p.2
  change digitBit a.val ((signalNumber d).rank p).val =
    digitBit b.val ((signalNumber d).rank p).val at digits
  rw [rank] at digits
  exact digits

/-- All fixed-width bit strings represent site records, with one string per record. -/
noncomputable def recordEquiv (d : ℕ) : Fin (2 ^ (8 * packSlots d)) ≃ SiteRecord d :=
  Equiv.ofBijective (readRecord d) ((Fintype.bijective_iff_injective_and_card (readRecord d)).mpr
    ⟨readRecord_injective d, by
      simp [Fintype.card_fun, Fintype.card_prod]
      change 2 ^ (8 * packSlots d) = (2 ^ 2) ^ (packSlots d * 4)
      rw [← pow_mul]
      congr 1
      omega⟩)

theorem recordEquiv_apply (d : ℕ) (n : Fin (2 ^ (8 * packSlots d))) :
    recordEquiv d n = readRecord d n := rfl

#print axioms Andreev.OddPack.recordEquiv
#print axioms Andreev.OddPack.recordEquiv_apply

end Andreev.OddPack
