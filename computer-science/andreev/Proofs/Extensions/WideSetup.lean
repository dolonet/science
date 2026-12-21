import WideFamily
import SingleWord

namespace Andreev.Bit.WideFamily

open Andreev.Unroll DG285.Membership.FieldInput

theorem setup_time (u : UniversalFamily) :
    WordTime (@word u) (fun i => i.setup.word) := by
  let size (i : WideFamily u) := i.size
  have source := WordTime.self (@word u)
  have lengthWord : WordTime (@word u) (fun i => sizeWord (size i)) := source.left
  have circuit := lengthWord.trans (u.build.reindex size)
  have gates := lengthWord.trans (u.gateCount.reindex size)
  have rawTime : WordTime (@word u) (fun i => i.setup.raw) :=
    circuit.pair (gates.pair source.right)
  exact rawTime.trans (WideInput.raw_time (@setup u) (fun _ => rfl))

theorem shorter {u : UniversalFamily} (i : WideFamily u) :
    i.word.length ≤ i.setup.word.length := by
  refine (le_trans ?_ i.setup.raw_length)
  have sizeLe := u.lower i.size
  simp only [word, setup, WideInput.raw, WideInput.ofCircuit, sizeWord,
    wordPair_length, marks_length]
  omega

end Andreev.Bit.WideFamily

#print axioms Andreev.Bit.WideFamily.setup_time
#print axioms Andreev.Bit.WideFamily.shorter
