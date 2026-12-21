import EncodeSetting

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

private theorem codeDigitTime {c : I → Fin 4} {b : I → Bool}
    (code : ValueTime x (fun _ => Numbering.fin 4) c)
    (bit : ValueTime x (fun _ => Numbering.bool) b) :
    WordTime x (fun i => [codeDigit (c i) (b i)]) :=
  code.toSymbol.two bit.toSymbol codeDigit

private theorem topOpEntryTime {n m s r : I → ℕ}
    {C : ∀ i, RawCircuit (n i) (m i)} {ab : I → Bool × Bool}
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i)))
    (block : WordTime x (fun i => marks (r i)))
    (args : ValueTime x (fun _ => Numbering.bool.prod Numbering.bool) ab) :
    WordTime x (fun i => [topOp (s i) (C i) (r i) (ab i).1 (ab i).2]) := by
  refine args.toSymbol.finiteCases ?_
  intro p
  refine ((circuit.reindex Subtype.val).topOp (bound.reindex Subtype.val)
    (block.reindex Subtype.val) p.1 p.2).congr (fun _ => rfl) ?_
  intro j
  rw [j.property]

variable {n m s d : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

private theorem compileDigitTime
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i)))
    (depth : WordTime x (fun i => marks (d i)))
    (width : WordTime x (fun i => marks (2^(d i))))
    (hm : ∀ i, m i ≤ s i)
    {a : ∀ i, ProgramSlot (s i) (d i)}
    (arg : ValueTime x (fun i => programNumber (s i) (d i)) a) :
    WordTime x (fun i => [(directProgram (d i) (C i) (hm i)).digit (a i)]) := by
  have digitSize : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have boolPairSize := digitSize.prod digitSize
  have ports : WordTime x (fun i => marks (portWidth (d i))) :=
    (WordTime.fixed x (marks 4)).mul width
  have laneSize : SizeTime x (fun i => laneNumber (d i)) := depth.laneSizeTime ports
  have routeSize := laneSize.prod digitSize
  have opSize := (SizeTime.fin width).prod boolPairSize
  have chain := circuit.gateChain bound width hm
  let Route (i : I) := Lane (d i) × Bool
  let Op (i : I) := Fin (2^(d i)) × Bool × Bool
  let Rest := (i : I) × {t : Route i ⊕ Op i ⊕ Fin (s i) // a i = .inr t}
  let Last := (k : Rest) × {t : Op k.1 ⊕ Fin (s k.1) // k.2.val = .inr t}
  refine arg.sumCases routeSize ?_ ?_
  · intro ret
    let Ret := (i : I) × {t : Route i // a i = .inl t}
    let src : Ret → I := Sigma.fst
    have two := digitSize.pull src (WordTime.self _)
    have code := (chain.pull src (WordTime.self _)).retAt
      (depth.reindex src) (ret.fst two)
    refine (codeDigitTime code (ret.snd two)).congr (fun _ => rfl) ?_
    intro j
    exact congrArg (fun t => [(directProgram (d (src j)) (C (src j)) (hm (src j))).digit t])
      j.2.property.symm
  · intro tail
    refine tail.sumCases (routeSize.pull (Sigma.fst : Rest → I) (WordTime.self _)) ?_ ?_
    · intro send
      let Send := (k : Rest) × {t : Route k.1 // k.2.val = .inl t}
      let src (j : Send) := j.1.1
      have two := digitSize.pull src (WordTime.self _)
      have code := (chain.pull src (WordTime.self _)).sendAt
        (depth.reindex src) (send.fst two)
      refine (codeDigitTime code (send.snd two)).congr (fun _ => rfl) ?_
      intro j
      have slotEq := j.1.2.property.trans (congrArg Sum.inr j.2.property)
      exact congrArg
        (fun t => [(directProgram (d (src j)) (C (src j)) (hm (src j))).digit t]) slotEq.symm
    · intro tail
      let src (j : Last) := j.1.1
      refine tail.sumCases (opSize.pull src (WordTime.self _)) ?_ ?_
      · intro op
        let Oper := (k : Last) × {t : Op k.1.1 // k.2.val = .inl t}
        let source (j : Oper) := src j.1
        have four := boolPairSize.pull source (WordTime.self _)
        refine (topOpEntryTime (circuit.reindex source)
          (bound.reindex source) (op.fst four) (op.snd four)).congr
          (fun _ => rfl) ?_
        intro j
        have slotEq := j.1.1.2.property.trans
          (congrArg Sum.inr (j.1.2.property.trans (congrArg Sum.inr j.2.property)))
        exact congrArg
          (fun t => [(directProgram (d (source j)) (C (source j)) (hm (source j))).digit t])
          slotEq.symm
      · intro pad
        let Pad := (k : Last) × {t : Fin (s k.1.1) // k.2.val = .inr t}
        let source (j : Pad) := src j.1
        have count := (circuitWord_inputCount_time circuit).reindex source
        have idx : WordTime (fun j : Pad => x (source j))
            (fun j => marks j.2.val.val) := pad
        refine (count.le idx).congr (fun _ => rfl) ?_
        intro j
        have slotEq := j.1.1.2.property.trans
          (congrArg Sum.inr (j.1.2.property.trans (congrArg Sum.inr j.2.property)))
        exact congrArg
          (fun t => [(directProgram (d (source j)) (C (source j)) (hm (source j))).digit t])
          slotEq.symm

/-- Pack the routing selectors, truth-table bits and padding flags in polynomial time. -/
theorem WordTime.compileBitsTime
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i)))
    (depth : WordTime x (fun i => marks (d i)))
    (width : WordTime x (fun i => marks (2^(d i))))
    (hm : ∀ i, m i ≤ s i) :
    WordTime x (fun i => List.ofFn (compileBits (d i) (C i) (hm i))) := by
  have digitSize : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have ports : WordTime x (fun i => marks (portWidth (d i))) :=
    (WordTime.fixed x (marks 4)).mul width
  have laneSize : SizeTime x (fun i => laneNumber (d i)) := depth.laneSizeTime ports
  have routeSize := laneSize.prod digitSize
  have opSize := (SizeTime.fin width).prod (digitSize.prod digitSize)
  have domain : SizeTime x (fun i => programNumber (s i) (d i)) :=
    routeSize.sum (routeSize.sum (opSize.sum (SizeTime.fin bound)))
  change WordTime x
    (fun i => List.ofFn (fun j => (directProgram (d i) (C i) (hm i)).digit
      ((programNumber (s i) (d i)).elem j)))
  apply TestTime.toBools
  refine TestTime.build _ domain ?_
  intro J B _ y f v env arg
  refine (compileDigitTime (env.trans (circuit.reindex f)) (env.trans (bound.reindex f))
    (env.trans (depth.reindex f)) (env.trans (width.reindex f))
    (fun j => hm (f j)) arg).congr (fun _ => rfl) ?_
  intro j
  apply congrArg (fun b => [b])
  exact Bool.eq_iff_iff.mpr (truthBit_iff _).symm

#print axioms WordTime.compileBitsTime

end Andreev.Bit
