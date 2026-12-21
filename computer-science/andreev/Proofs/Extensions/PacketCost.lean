import PacketSource
import PacketWrite
import PacketEncode
import PacketRead
import SubfieldLemma

namespace Andreev.Bit

open Andreev.Subfield PacketRequest

/-- All three machines refer to the same lists, coordinate maps, and bijection. -/
theorem PacketRequest.arbitrary_second :
    ∃ w : ∀ i : PacketRequest, Result i, (∀ i, (w i).s.Correct) ∧
      Writes w ∧ Encodes w ∧ Decodes w := by
  obtain ⟨b,g,t,s,clock⟩ := setup
  let w (i : PacketRequest) : Result i := ⟨b i,g i,t i,s i⟩
  have ready : Ready w := clock
  exact ⟨w,fun i => (s i).correct,ready.writes,ready.encodes,ready.decodes⟩

#print axioms PacketRequest.arbitrary_second

end Andreev.Bit
