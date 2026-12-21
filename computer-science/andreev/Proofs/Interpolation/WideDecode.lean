import WideTime
import AutoInverse

namespace Andreev.Bit.WideInput

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

theorem Timed.inverse {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → WideInput} {w : ∀ i, (s i).Table} (h : Timed x s w)
    (env : WordTime x (fun i => (s i).word)) :
    WordTime
      (fun z : Fits s w =>
        wordPair (x z.1) (bitTape (index (s z.1).a.f (s z.1).a.monic) z.2.val))
      (fun z => List.ofFn ((w z.1).equiv z.2).val) := by
  let arg (z : Fits s w) :=
    wordPair (x z.1) (bitTape (index (s z.1).a.f (s z.1).a.monic) z.2.val)
  let t (z : Fits s w) : PresentedInstance := ⟨(s z.1).descriptor (w z.1), z.2⟩
  have self := WordTime.self arg
  have base := self.left
  have wide := base.trans (env.reindex (fun z : Fits s w => z.1))
  have old := wide.left
  have n := (BuildInput.graphTime.pull (fun z : Fits s w => (s z.1).a) old).inputs
  have field := old.right.right.left
  have cap := wide.right
  have addresses := base.trans (h.addresses.reindex (fun z : Fits s w => z.1))
  have tags : WordTime arg (fun z => List.ofFn (t z).1.spec.tags) := by
    refine (base.trans ((h.lists true).reindex (fun z : Fits s w => z.1))).congr
      (fun _ => rfl) ?_
    intro z
    apply congrArg List.ofFn
    funext j
    let ij := finProdFinEquiv.symm j
    let P := index (s z.1).a.f (s z.1).a.monic ij.2 ∈ (w z.1).symbols ij.1 true
    change truthBit P = decide P
    classical
    by_cases hp : P <;> simp [truthBit, hp]
  have input : WordTime arg (fun z => presentationInput (t z)) :=
    field.pair ((cap.pair n).pair ((addresses.pair tags).pair self.right))
  refine (input.trans (presentedReadout.reindex t)).congr (fun _ => rfl) ?_
  intro z
  exact List.ofFn_eq_map.symm

end Andreev.Bit.WideInput

#print axioms Andreev.Bit.WideInput.Timed.inverse
