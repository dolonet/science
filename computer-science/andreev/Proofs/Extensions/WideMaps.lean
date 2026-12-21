import WideFamily
import WideDecode
import SwitchRows
import BitPieces
import FamilyTime

namespace Andreev.Bit.WideFamily

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable {u : UniversalFamily} {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → WideFamily u} {w : ∀ i, (s i).Table}

theorem forward_time (h : WideInput.Timed x (fun i => (s i).setup) w) :
    WordTime (fun z : Accept s => encodeWord x z)
      (fun z => bitTape (index (s z.1).f (s z.1).monic)
        (forwardPoly ((w z.1).programmed z.2.1) z.2.2)) := by
  let full (z : Accept s) : WideInput.Accepted (fun i => (s i).setup) :=
    ⟨z.1, Fin.append z.2.1 z.2.2.val, z.2.2.property⟩
  have source := WordTime.self (fun z : Accept s => encodeWord x z)
  have bits := WordTime.finAppend (fun z : Accept s => z.2.1)
    (fun z => z.2.2.val) source.right.left source.right.right
  exact (source.left.pair bits).trans (h.forward.reindex full)

theorem inverse_time (env : WordTime x (fun i => (s i).word))
    (base : WordTime x (fun i => (s i).setup.word))
    (h : WideInput.Timed x (fun i => (s i).setup) w) :
    WordTime (fun z : Fit s w => decodeWord x z)
      (fun z => List.ofFn (((w z.1).programmed z.2.1).equiv z.2.2).val) := by
  let full (z : Fit s w) : WideInput.Fits (fun i => (s i).setup) w :=
    ⟨z.1, z.2.2.val, fun a =>
      (((w z.1).programmed_matrix z.2.1 a _).mp (z.2.2.property a)).1⟩
  have source := WordTime.self (fun z : Fit s w => decodeWord x z)
  have bits := (source.left.pair source.right.right).trans ((h.inverse base).reindex full)
  have switches := env.left.trans (programCount_time.reindex (fun i => (s i).size))
  have counts := source.left.trans (switches.reindex (fun z : Fit s w => z.1))
  have sizes := source.left.trans (env.left.reindex (fun z : Fit s w => z.1))
  exact WordTime.finSuffix
    (fun z : Fit s w => ((w z.1).equiv (full z).2).val) bits counts sizes

end Andreev.Bit.WideFamily

#print axioms Andreev.Bit.WideFamily.forward_time
#print axioms Andreev.Bit.WideFamily.inverse_time
