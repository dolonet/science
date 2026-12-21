import PacketInput

namespace Andreev.Bit

namespace PacketRequest

variable (i : PacketRequest)

theorem bounds :
    i.f.size ≤ i.k.size ∧ i.r ≤ i.k.size ∧ i.v.size ≤ i.k.size ∧
      i.r * Fintype.card i.V ^ 2 ≤ i.k.size := by
  have fields : Fintype.card i.F ≤ Fintype.card i.K :=
    Fintype.card_le_of_injective (algebraMap i.F i.K) (algebraMap i.F i.K).injective
  have fit := i.a.fit.trans fields
  have n := i.a.pos
  have r := i.q.length
  have nsq : Fintype.card i.V ≤ Fintype.card i.V ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [Numbering.size_card]
  exact ⟨fields, (Nat.le_mul_of_pos_right _ (by positivity)).trans fit,
    nsq.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans fit), fit⟩

theorem length : i.word.length ≤ 12 * i.k.size ^ 3 := by
  obtain ⟨hf, hr, hv, _⟩ := i.bounds
  have hk : 1 ≤ i.k.size := by
    rw [Numbering.size_card]
    exact Fintype.card_pos
  simp only [word, wordPair_length, field_length, packetArray, numericTable_length,
    marks_length, Numbering.prod]
  calc
    _ ≤ (i.k.size + (i.k.size ^ 3 + i.k.size ^ 3)) +
          (i.k.size + (i.k.size ^ 3 + i.k.size ^ 3)) +
          (i.k.size * i.k.size + i.k.size +
            (i.k.size + (i.k.size * i.k.size + i.k.size * i.k.size * i.k.size))) := by
      gcongr
    _ ≤ 12 * i.k.size ^ 3 := by
      have square : i.k.size * i.k.size ≤ i.k.size ^ 3 := by
        rw [pow_succ, pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have linear : i.k.size ≤ i.k.size ^ 3 :=
        (Nat.le_mul_of_pos_right _ (by omega)).trans square
      have cube : i.k.size * i.k.size * i.k.size = i.k.size ^ 3 := by ring
      rw [cube]
      omega

end PacketRequest

#print axioms PacketRequest.bounds
#print axioms PacketRequest.length

end Andreev.Bit
