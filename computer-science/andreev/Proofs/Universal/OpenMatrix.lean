import OpenRows
import VectorRows

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- Write the complete row-major matrix after applying the supplied program. -/
theorem RepresentationTime.openMatrix {w : Construction} (h : RepresentationTime id w) :
    WordTime SwitchWord.word (SwitchWord.matrix w) := by
  let base (z : SwitchWord) := z.1.base
  let field (z : SwitchWord) := (base z).number
  let inputs (z : SwitchWord) := Numbering.fin (base z).n
  let switches (z : SwitchWord) := Numbering.fin z.1.b
  have input := WordTime.self SwitchWord.word
  have baseWord : WordTime SwitchWord.word (fun z => (base z).word) := input.left.left
  have programWord : WordTime SwitchWord.word (fun z => List.ofFn z.2) := input.right
  have fieldSize : SizeTime SwitchWord.word field :=
    BuildInput.field_time.size.pull base baseWord
  have switchSize : SizeTime SwitchWord.word switches := input.left.right.left
  have cells : TestTime SwitchWord.word (fun z => (field z).prod (field z))
      (fun z p => (w (base z)).matrix p.1 p.2 = true) :=
    TestTime.ofBools (baseWord.trans (h.cells.reindex base))
  have addresses : MapTime SwitchWord.word inputs field
      (fun z i => (w (base z)).address i) :=
    baseWord.trans (h.addresses.reindex base)
  have lists (b : Bool) : TestTime SwitchWord.word (fun z => (inputs z).prod (field z))
      (fun z p => p.2 ∈ (w (base z)).symbols p.1 b) :=
    baseWord.trans ((h.lists b).reindex base)
  have timed : TestTime SwitchWord.word (fun z => (field z).prod (field z))
      (fun z p => ((w (base z)).programmed z.2).matrix p.1 p.2 = true) := by
    refine TestTime.build _ (fieldSize.prod fieldSize) ?_
    intro J B _ y s p env cell
    have size := fieldSize.pull s env
    have row := cell.fst size
    have column := cell.snd size
    have count := switchSize.pull s env
    have keeps : TestTime y (fun j => switches (s j))
        (fun j i => (p j).1 = (w (base (s j))).address (Fin.castAdd (s j).1.s i) →
          (p j).2 ∈ (w (base (s j))).symbols (Fin.castAdd (s j).1.s i) ((s j).2 i)) := by
      refine TestTime.build _ count ?_
      intro L C _ v r i localEnv pos
      have fromInput := localEnv.trans (env.reindex r)
      have localSize := fieldSize.pull (s ∘ r) fromInput
      have fullPos : ValueTime v (fun l => inputs (s (r l)))
          (fun l => Fin.castAdd (s (r l)).1.s (i l)) := pos
      have addr := (addresses.pull (s ∘ r) fromInput).apply localSize fullPos
      have atSwitch := (row.pull r localEnv).eq addr
      have pair := fullPos.pair (column.pull r localEnv) localSize
      have selected := WordTime.ofFn (fun l => (s (r l)).2) i
        (fromInput.trans (programWord.reindex (s ∘ r))) pos
      have members (b : Bool) := ((lists b).pull (s ∘ r) fromInput).apply pair
      have member : WordTime v (fun l => [truthBit
          ((p (r l)).2 ∈ (w (base (s (r l)))).symbols
            (Fin.castAdd (s (r l)).1.s (i l)) ((s (r l)).2 (i l)))]) := by
        refine (selected.cond (members true) (members false)).congr (fun _ => rfl) ?_
        intro l
        cases hbit : (s (r l)).2 (i l) <;> simp [Function.comp_def, hbit]
      exact atSwitch.truthImplies member
    refine (((cells.pull s env).apply cell).truthAnd (keeps.all count)).congr
      (fun _ => rfl) ?_
    intro j
    apply congrArg (fun proposition : Prop => [truthBit proposition])
    exact propext (((w (base (s j))).programmed_matrix (s j).2 (p j).1 (p j).2).symm)
  exact timed.toBools

#print axioms RepresentationTime.openMatrix

end Andreev.Bit
