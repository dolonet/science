import TimedRepresentation

namespace Andreev.Bit

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable {I : Type*}

abbrev Fitting (s : I → BuildInput) (w : ∀ i, (s i).Table) :=
  (i : I) × {f : BoundedPolynomial (AdjoinRoot (s i).f) (s i).k //
    ∀ u, (w i).matrix u (f.val.eval u) = true}

theorem RepresentationTime.inverse {s : I → BuildInput} {w : ∀ i, (s i).Table}
    (h : RepresentationTime s w) :
    WordTime
      (fun z : Fitting s w =>
        wordPair (s z.1).word (bitTape (index (s z.1).f (s z.1).monic) z.2.val))
      (fun z => List.ofFn ((w z.1).equiv z.2).val) := by
  let arg (z : Fitting s w) :=
    wordPair (s z.1).word (bitTape (index (s z.1).f (s z.1).monic) z.2.val)
  let t (z : Fitting s w) : PresentedInstance := ⟨(s z.1).descriptor (w z.1), z.2⟩
  have self := WordTime.self arg
  have env := self.left
  have n := (BuildInput.graphTime.pull (fun z : Fitting s w => s z.1) env).inputs
  have field := env.right.right.left
  have cap := env.right.right.right.right
  have addresses := env.trans (h.addresses.reindex (fun z : Fitting s w => z.1))
  have tags : WordTime arg (fun z => List.ofFn (t z).1.spec.tags) := by
    refine (env.trans ((h.lists true).reindex (fun z : Fitting s w => z.1))).congr
      (fun _ => rfl) ?_
    intro z
    apply congrArg List.ofFn
    funext j
    let ij := finProdFinEquiv.symm j
    let P := index (s z.1).f (s z.1).monic ij.2 ∈ (w z.1).symbols ij.1 true
    change truthBit P = decide P
    classical
    by_cases hp : P <;> simp [truthBit, hp]
  have input : WordTime arg (fun z => presentationInput (t z)) :=
    field.pair ((cap.pair n).pair ((addresses.pair tags).pair self.right))
  refine (input.trans (presentedReadout.reindex t)).congr (fun _ => rfl) ?_
  intro z
  exact List.ofFn_eq_map.symm

#print axioms Fitting
#print axioms RepresentationTime.inverse

end Andreev.Bit
