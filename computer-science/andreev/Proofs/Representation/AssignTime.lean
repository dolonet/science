import BlockValue

namespace Andreev.Bit

open Andreev.Network.Native Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}
  {b : ∀ i, Fin (n i) → Bool}

theorem WordTime.assignmentFromEval (h : WordTime x (fun i => circuitWord (C i)))
    (hb : MapTime x (fun i => Numbering.fin (n i)) (fun _ => Numbering.bool) b)
    (he : MapTime x (fun i => Numbering.fin (m i)) (fun _ => Numbering.bool)
      (fun i => (C i).eval (b i))) :
    MapTime x (fun i => wireNum (n i) (m i)) (fun _ => Numbering.bool)
      (fun i => assignment (C i) (b i)) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  refine MapTime.build _ (wireSize hn hm) SizeTime.bool ?_
  intro J B _ y s w env arg
  refine ValueTime.sumCases SizeTime.bool (f := fun j =>
    (Numbering.fin (n (s j))).sum (gateNum (m (s j)))) arg ?_ ?_
  · intro a
    refine a.congr (fun _ => rfl) ?_
    intro z
    exact congrArg (fun u =>
      marks (Numbering.bool.rank (assignment (C (s z.1)) (b (s z.1)) u)).val) z.2.property.symm
  · intro inner
    let T := (j : J) × {u // w j = Sum.inr u}
    let r : T → I := fun z => s z.1
    have old := env.reindex (fun z : T => z.1)
    have ht := SizeTime.fin (old.trans (hn.reindex r))
    refine ValueTime.sumCases ht inner ?_ ?_
    · intro a
      let S := (z : T) × {u // z.2.val = Sum.inl u}
      have v := hb.pull (fun z : S => r z.1) (old.reindex Sigma.fst)
      refine (v.apply SizeTime.bool a).congr (fun _ => rfl) ?_
      intro z
      have hw := z.1.2.property.trans (congrArg Sum.inr z.2.property)
      exact congrArg (fun u =>
        marks (Numbering.bool.rank (assignment (C (s z.1.1)) (b (s z.1.1)) u)).val) hw.symm
    · intro g
      let S := (z : T) × {u // z.2.val = Sum.inr u}
      let t : S → I := fun z => r z.1
      have back := old.reindex (fun z : S => z.1)
      have val := (back.trans (h.reindex t)).blockValue
        (hb.pull t back) (he.pull t back) g
      refine val.congr (fun _ => rfl) ?_
      intro z
      have hw := z.1.2.property.trans (congrArg Sum.inr z.2.property)
      exact congrArg (fun u =>
        marks (Numbering.bool.rank (assignment (C (s z.1.1)) (b (s z.1.1)) u)).val) hw.symm

#print axioms WordTime.assignmentFromEval

end Andreev.Bit
