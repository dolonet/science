import NetTime

namespace Andreev.Bit

open Andreev.Unroll Andreev.Network Andreev.Network.Native

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

theorem WordTime.compileDest (h : WordTime x (fun i => circuitWord (C i))) :
    MapTime x (fun i => gateNum (m i)) (fun i => wireNum (n i) (m i))
      (fun i => (Native.compile (C i)).dest) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  refine MapTime.build _ (gateSize hm) (wireSize hn hm) ?_
  intro J B _ y s g env arg
  exact ValueTime.inr SizeTime.bool
    (ValueTime.inr ((SizeTime.fin hn).pull s env) arg)

theorem WordTime.compileInput (h : WordTime x (fun i => circuitWord (C i))) :
    MapTime x (fun i => Numbering.fin (n i)) (fun i => wireNum (n i) (m i))
      (fun i => (Native.compile (C i)).input) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  refine MapTime.build _ (SizeTime.fin hn) (wireSize hn hm) ?_
  intro J B _ y s v _ arg
  exact ValueTime.inr SizeTime.bool (ValueTime.inl arg)

private theorem outputGateTime (h : WordTime x (fun i => circuitWord (C i))) :
    ValueTime x (fun i => gateNum (m i)) (fun i => ((C i).output, (2, 3))) := by
  have slotSize : SizeTime x (fun _ => (Numbering.fin 3).prod (Numbering.fin 4)) :=
    WordTime.fixed x _
  have slot : ValueTime x (fun _ => (Numbering.fin 3).prod (Numbering.fin 4))
      (fun _ => (2, 3)) := WordTime.fixed x _
  exact ValueTime.pair
    (e := fun i => Numbering.fin (m i)) (circuitWord_output_time h) slot slotSize

private theorem gateAllowedBit {p q : ℕ} (c : RawCircuit p q) (g : Gate q) (b : Bool) :
    (!truthBit (g = (c.output, 2, 3)) || b) =
      truthBit ((Native.compile c).allowed (.inr (.inr g)) b) := by
  rcases g with ⟨j, l, k⟩
  apply Bool.eq_iff_iff.mpr
  change (!truthBit ((j, l, k) = (c.output, 2, 3)) || b) = true ↔
    truthBit (j = c.output → l = 2 → k = 3 → b = true) = true
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, truthBit_iff, Prod.mk.injEq]
  change (¬(truthBit (j = c.output ∧ l = 2 ∧ k = 3) = true) ∨ b = true) ↔ _
  rw [not_congr (truthBit_iff _)]
  tauto

theorem WordTime.compileAllowed (h : WordTime x (fun i => circuitWord (C i))) (b : Bool) :
    TestTime x (fun i => wireNum (n i) (m i)) (fun i w => (Native.compile (C i)).allowed w b) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  refine TestTime.build _ (wireSize hn hm) ?_
  intro J B _ y s w env arg
  change ValueTime y (fun j => Numbering.bool.sum
    ((Numbering.fin (n (s j))).sum (gateNum (m (s j))))) w at arg
  refine arg.sumCases SizeTime.bool ?_ ?_
  · intro l
    refine (l.toSymbol.trans (WordTime.symbol _ (fun a => [truthBit (b = a)]))).congr
      (fun _ => rfl) ?_
    intro z
    exact congrArg (fun w => [truthBit ((Native.compile (C (s z.1))).allowed w b)])
      z.2.property.symm
  · let R := (j : J) × {v : Fin (n (s j)) ⊕ Gate (m (s j)) // w j = .inr v}
    intro r
    have ns := (SizeTime.fin hn).pull s env
    refine r.sumCases (WordTime.reindex ns (Sigma.fst : R → J)) ?_ ?_
    · intro _
      refine (WordTime.fixed _ [true]).congr (fun _ => rfl) ?_
      intro z
      have hw := z.1.2.property.trans (congrArg Sum.inr z.2.property)
      calc
        [true] = [truthBit True] := congrArg (fun t => [t]) ((truthBit_iff True).mpr trivial).symm
        _ = _ := congrArg
          (fun w => [truthBit ((Native.compile (C (s z.1.1))).allowed w b)]) hw.symm
    · let G := (z : R) × {v : Gate (m (s z.1)) // z.2.val = .inr v}
      intro g
      have out := (outputGateTime h).pull (fun z : G => s z.1.1)
        (env.reindex (fun z : G => z.1.1))
      have test := (g.eq out).trans (WordTime.symbol _ (fun t => [!t || b]))
      refine test.congr (fun _ => rfl) ?_
      intro z
      have hw := z.1.2.property.trans (congrArg Sum.inr z.2.property)
      calc
        _ = [truthBit ((Native.compile (C (s z.1.1))).allowed (.inr (.inr z.2.val)) b)] :=
          congrArg (fun t => [t]) (gateAllowedBit _ _ _)
        _ = _ := congrArg
          (fun w => [truthBit ((Native.compile (C (s z.1.1))).allowed w b)]) hw.symm

#print axioms WordTime.compileDest
#print axioms WordTime.compileInput
#print axioms WordTime.compileAllowed

end Andreev.Bit
