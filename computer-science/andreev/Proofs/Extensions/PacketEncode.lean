import PacketCode
import PacketForward

namespace Andreev.Bit.PacketRequest

theorem Ready.encodes {w : ∀ i : PacketRequest, Result i} (h : Ready w) : Encodes w := by
  let input (d : Inputs) := wordPair d.1.word (vector d.1 d.2)
  change SettingClock word v f k (fun i => (w i).s) at h
  have setting := h.pull (Sigma.fst : Inputs → PacketRequest)
    (WordTime.fst (fun d : Inputs => d.1.word) (fun d => vector d.1 d.2))
  have dataTime : MapTime input (fun d => d.1.v) (fun d => d.1.f) (fun d => d.2) :=
    WordTime.snd (fun d : Inputs => d.1.word) (fun d => vector d.1 d.2)
  have coeffTime : WordTime input
      (fun d => (w d.1).coeffs ((w d.1).s.readings d.2)) :=
    setting.forward dataTime
  refine coeffTime.orderPower 13 3 ?_
  intro d
  obtain ⟨hf, _, hv, _⟩ := d.1.bounds
  have hq : 1 ≤ d.1.k.size := by
    rw [Numbering.size_card]
    exact Fintype.card_pos
  have hvec : (vector d.1 d.2).length ≤ d.1.k.size ^ 3 := by
    rw [vector, packetArray, numericTable_length]
    calc
      _ ≤ d.1.k.size * d.1.k.size := Nat.mul_le_mul hv hf
      _ ≤ d.1.k.size ^ 3 := by
        rw [pow_succ, pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
  calc
    (input d).length = d.1.word.length + (vector d.1 d.2).length := wordPair_length _ _
    _ ≤ 13 * d.1.k.size ^ 3 := by
      have hw := d.1.length
      omega

#print axioms Andreev.Bit.PacketRequest.Ready.encodes

end Andreev.Bit.PacketRequest
