import PacketCode
import PacketInverse

namespace Andreev.Bit.PacketRequest

open Andreev.Subfield

/-- Decode every accepted polynomial in time polynomial in the field order. -/
theorem Ready.decodes {w : ∀ i : PacketRequest, Result i} (h : Ready w) : Decodes w := by
  change SettingClock word v f k (fun i => (w i).s) at h
  let request : Fits w → List _ := fun Z => Z.1.word
  let coeffs : Fits w → List _ := fun Z => (w Z.1).coeffs Z.2
  have clock := h.pull (fun Z : Fits w => Z.1) (WordTime.fst request coeffs)
  have tape : MapTime (fun Z => wordPair (request Z) (coeffs Z))
      (fun Z => Numbering.fin (w Z.1).g.A.card) (fun Z => Z.1.k)
      (fun Z j => Z.2.val.val.coeff j.val) :=
    WordTime.snd request coeffs
  have read := clock.inverse tape (fun Z j => (w Z.1).s.readings_site Z.2 j)
  refine read.orderPower 13 3 ?_
  intro Z
  obtain ⟨_, _, _, hcard⟩ := Z.1.bounds
  have hfront : (w Z.1).g.A.card ≤ Z.1.k.size := by
    rw [(w Z.1).g.size]
    exact hcard
  have hk : 1 ≤ Z.1.k.size := by
    rw [Numbering.size_card]
    exact Fintype.card_pos
  have hsquare : Z.1.k.size * Z.1.k.size ≤ Z.1.k.size ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.le_mul_of_pos_right _ hk
  have hcoeffs : (coeffs Z).length ≤ Z.1.k.size ^ 3 := by
    simp only [coeffs, Result.coeffs, packetArray, numericTable_length, Numbering.fin]
    exact (Nat.mul_le_mul_right _ hfront).trans hsquare
  change (wordPair (request Z) (coeffs Z)).length ≤ _
  rw [wordPair_length]
  have hrequest : (request Z).length ≤ 12 * Z.1.k.size ^ 3 := Z.1.length
  omega

#print axioms Andreev.Bit.PacketRequest.Ready.decodes

end Andreev.Bit.PacketRequest
