import SwapControlTime
import TapTime
import SumDomain
import ScalarBits
import GateOpTime

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m s d : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

private theorem timeTrue {b : I → Bool} (time : WordTime x (fun i => [b i])) :
    WordTime x (fun i => [truthBit (b i = true)]) :=
  time.congr (fun _ => rfl) (fun i => congrArg (fun c => [c])
    (Bool.eq_iff_iff.mpr (truthBit_iff (b i = true))).symm)

private theorem innerTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i)
    {z : ∀ i, Compact.Inner (d i) × Fin 6}
    (arg : ValueTime x (fun i =>
      ((Numbering.fin (d i)).prod (Numbering.fin (2^(d i)))).prod (Numbering.fin 6)) z) :
    WordTime x (fun i => [Compact.compile (d i) (C i) (hm i) (big i) (.inl (z i))]) := by
  let h (i : I) := d i-(z i).1.1.val-1
  have above (i : I) : h i + 1 ≤ d i := by
    have := (z i).1.1.isLt
    dsimp [h]
    omega
  have const (i : ℕ) : SizeTime x (fun _ => Numbering.fin i) := WordTime.fixed x (marks i)
  have location := arg.fst (const 6)
  have word := location.snd t.blocks
  have level := location.fst t.blocks
  have height : WordTime x (fun i => marks (h i)) :=
    (t.depth.sub level).sub (WordTime.fixed x (marks 1))
  have parentHeight := height.add (WordTime.fixed x (marks 1))
  let a i := (blockEquiv (above i)).symm (z i).1.2
  have aIndex := t.unblock parentHeight above word
  have width := t.width.twoBelow parentHeight above
  have path : WordTime x (fun i => marks (a i).1.val) := aIndex.fst width
  have index : WordTime x (fun i => marks (a i).2.val) := aIndex.snd width
  have code := arg.snd (const 6)
  have three := WordTime.fixed x (marks 3)
  have remainder : ValueTime x (fun _ => Numbering.fin 3)
      (fun i => Compact.decodedControl (z i).2) := code.mod three
  have pair : ValueTime x (fun i => Numbering.fin (portWidth (h i)))
      (fun i => Compact.blockPair (a i).2 (Compact.decodedPair (z i).2)) :=
    ((WordTime.fixed x (marks 2)).mul index).add (code.div three)
  have run := (circuit.gateChain t.bound t.blocks hm).swapControl t.depth height path
    above pair remainder
  apply run.congr (fun _ => rfl)
  intro i
  exact congrArg (fun c => [c])
    (Compact.write_inner_index (big i) _ _ _ _ (z i).1.1 (z i).1.2 (z i).2).symm

private def leafPosition (k : Fin 5) : (i : Fin 4) × Fin (swapLeafWidth i) :=
  match k.val with
  | 0 => ⟨1, ⟨0,by decide⟩⟩
  | 1 => ⟨2, ⟨0,by decide⟩⟩
  | 2 => ⟨2, ⟨1,by decide⟩⟩
  | 3 => ⟨3, ⟨0,by decide⟩⟩
  | _ => ⟨3, ⟨1,by decide⟩⟩

private theorem leafPosition_key : ∀ k : Fin 5, Compact.leafKey (leafPosition k).2 = k := by decide

private theorem blockEquiv_zero (v : Fin (2^d i)) :
    blockEquiv (Nat.zero_le (d i)) (v,0) = v := by
  apply Fin.ext
  rw [blockEquiv_apply]
  simp [blockWord, reverseBlock]

private theorem leafTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i)
    {z : ∀ i, Fin (2^(d i)) × Fin 5}
    (arg : ValueTime x (fun i =>
      (Numbering.fin (2^(d i))).prod (Numbering.fin 5)) z) :
    WordTime x (fun i => [Compact.compile (d i) (C i) (hm i) (big i) (.inr (.inr (.inl (z i))))]) := by
  have five : SizeTime x (fun _ => Numbering.fin 5) := WordTime.fixed x (marks 5)
  have word := arg.fst five
  have k := arg.snd five
  have chain := circuit.gateChain t.bound t.blocks hm
  have zero := WordTime.fixed x (marks 0)
  have path : WordTime x (fun i => marks (z i).1.val) := word
  have four : SizeTime x (fun _ => Numbering.fin 4) := WordTime.fixed x (marks 4)
  have codes := chain.pathReturn t.depth zero path (fun i => Nat.zero_le _)
  apply k.toSymbol.finiteCases
  intro j
  let r : {i // (z i).2 = j} → I := Subtype.val
  have read : ValueTime (fun i => x (r i)) (fun _ => Numbering.fin (portWidth 0))
      (fun _ => (leafPosition j).1) := WordTime.fixed _ (marks (leafPosition j).1.val)
  have env := WordTime.self (fun i => x (r i))
  have c := (codes.pull r env).apply (four.pull r env) read
  refine (c.toSymbol.trans (WordTime.symbol _ (fun b =>
    [packSwapLeaf (leafPosition j).1 b (leafPosition j).2]))).congr (fun _ => rfl) ?_
  intro i
  have digit := Compact.write_leaf (big (r i))
    (gateUses (s (r i)) (2^(d (r i))) (C (r i)) (hm (r i))).chain.compileSwaps
    (topOp (s (r i)) (C (r i))) (fun a => decide (n (r i) ≤ a.val)) (fun _ => false)
    (z (r i)).1 (leafPosition j).1 (leafPosition j).2
  rw [blockEquiv_zero, leafPosition_key] at digit
  change _ = [Compact.write _ _ _ _ _
    (.inr (.inr (.inl ((z (r i)).1,(z (r i)).2)))) ]
  rw [show (z (r i)).2 = j from i.property, digit]
  rfl

private theorem gateTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i)
    {z : ∀ i, Fin (s i+1) × Bool × Bool}
    (arg : ValueTime x (fun i =>
      (Numbering.fin (s i+1)).prod (Numbering.bool.prod Numbering.bool)) z) :
    WordTime x (fun i => [Compact.compile (d i) (C i) (hm i) (big i)
      (.inr (.inr (.inr (.inl (z i)))))]) := by
  have bools : SizeTime x (fun _ => Numbering.bool.prod Numbering.bool) := WordTime.fixed x (marks 4)
  have block := t.bound.add (arg.fst bools)
  have table := arg.snd bools
  apply table.toSymbol.finiteCases
  intro bits
  let r : {i // (z i).2 = bits} → I := Subtype.val
  refine ((circuit.reindex r).topOp (t.bound.reindex r) (block.reindex r) bits.1 bits.2).congr
    (fun _ => rfl) ?_
  intro i
  have eq : (z (r i)).2 = bits := i.property
  change [topOp (s (r i)) (C (r i)) (s (r i)+(z (r i)).1.val) bits.1 bits.2] =
    [topOp (s (r i)) (C (r i)) (s (r i)+(z (r i)).1.val) (z (r i)).2.1 (z (r i)).2.2]
  rw [eq]

private theorem dataTime (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i)
    {z : ∀ i, Fin (s i) × Bool}
    (arg : ValueTime x (fun i => (Numbering.fin (s i)).prod Numbering.bool) z) :
    WordTime x (fun i => [Compact.compile (d i) (C i) (hm i) (big i)
      (.inr (.inr (.inr (.inr (z i)))))]) := by
  have bool : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have index : WordTime x (fun i => marks (z i).1.val) := arg.fst bool
  have count := circuitWord_inputCount_time circuit
  have bit := (arg.snd bool).toSymbol
  refine ((count.le index).two bit (fun p flip => !flip && p)).congr (fun _ => rfl) ?_
  intro i
  cases b : (z i).2 <;> simp [Compact.compile, Compact.write, b]

/-- Compile all selected switch bits in their compact numbering. -/
theorem LayoutTime.compileTap (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i) :
    TestTime x (fun i => Compact.tapNumber (s i) (d i))
      (fun i j => Compact.compile (d i) (C i) (hm i) (big i) j = true) := by
  have bool : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have half : SizeTime x (fun _ => Numbering.fin 2) := WordTime.fixed x (marks 2)
  have five : SizeTime x (fun _ => Numbering.fin 5) := WordTime.fixed x (marks 5)
  have six : SizeTime x (fun _ => Numbering.fin 6) := WordTime.fixed x (marks 6)
  have words := SizeTime.fin t.blocks
  have inner := (SizeTime.fin t.depth).prod words
  have gates : SizeTime x (fun i => Numbering.fin (s i+1)) :=
    SizeTime.fin (t.bound.add (WordTime.fixed x (marks 1)))
  have ctl := inner.prod six
  have mask := inner.prod (bool.prod (half.prod bool))
  have leaf := words.prod five
  have gate := gates.prod (bool.prod bool)
  have data := (SizeTime.fin t.bound).prod bool
  change TestTime x (fun i => (_ : Numbering _).sum _) _
  refine TestTime.sumDom ctl (mask.sum (leaf.sum (gate.sum data))) ?_ ?_
  · refine TestTime.build _ ctl ?_
    intro J B _ y r z env arg
    exact timeTrue (innerTime (t.pull r env) (fun j => big (r j))
      (env.trans (circuit.reindex r)) (fun j => hm (r j)) arg)
  · refine TestTime.sumDom mask (leaf.sum (gate.sum data)) ?_ ?_
    · refine TestTime.build _ mask ?_
      intro J B _ y r z _env _arg
      apply timeTrue
      refine (WordTime.fixed y [false]).congr (fun _ => rfl) ?_
      intro i
      obtain ⟨⟨j,w⟩,b,a,q⟩ := z i
      congr 1
      symm
      unfold Compact.compile
      apply Compact.write_zeroMask <;> intros <;> rfl
    · refine TestTime.sumDom leaf (gate.sum data) ?_ ?_
      · refine TestTime.build _ leaf ?_
        intro J B _ y r z env arg
        exact timeTrue (leafTime (t.pull r env) (fun j => big (r j))
          (env.trans (circuit.reindex r)) (fun j => hm (r j)) arg)
      · refine TestTime.sumDom gate data ?_ ?_
        · refine TestTime.build _ gate ?_
          intro J B _ y r z env arg
          exact timeTrue (gateTime (t.pull r env) (fun j => big (r j))
            (env.trans (circuit.reindex r)) (fun j => hm (r j)) arg)
        · refine TestTime.build _ data ?_
          intro J B _ y r z env arg
          exact timeTrue (dataTime (fun j => big (r j))
            (env.trans (circuit.reindex r)) (fun j => hm (r j)) arg)

theorem LayoutTime.compileCompact (t : LayoutTime x s d) (num : Numbering Bit)
    (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i) :
    MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num)
      (fun i j => scalarBit (Compact.compile (d i) (C i) (hm i) (big i) j)) :=
  (t.compileTap big circuit hm).scalar t.tapSize num

#print axioms LayoutTime.compileTap
#print axioms LayoutTime.compileCompact

end Andreev.Bit
