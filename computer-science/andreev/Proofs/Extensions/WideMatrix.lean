import WideFamily
import WideTime

namespace Andreev.Bit.WideFamily

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

/-- Write the row-major matrix for the supplied program. -/
theorem matrix_time {u : UniversalFamily} {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → WideFamily u} {w : ∀ i, (s i).Table}
    (env : WordTime x (fun i => (s i).word))
    (base : WordTime x (fun i => (s i).setup.word))
    (h : WideInput.Timed x (fun i => (s i).setup) w) :
    WordTime (fun z : (i : I) × (s i).Program => wordPair (x z.1) (List.ofFn z.2))
      (fun z => List.ofFn (entries (index (s z.1).f (s z.1).monic) ((w z.1).programmed z.2))) := by
  let Z := (i : I) × (s i).Program
  let input (z : Z) := wordPair (x z.1) (List.ofFn z.2)
  let field (i : I) := (s i).setup.a.number
  let inputs (i : I) := Numbering.fin (s i).setup.a.n
  let switches (i : I) := Numbering.fin (programCount (s i).size)
  have read : WordTime input (fun z : Z => x z.1) := (WordTime.self input).left
  have program : WordTime input (fun z : Z => List.ofFn z.2) := (WordTime.self input).right
  have fieldSize : SizeTime x field :=
    BuildInput.field_time.size.pull (fun i => (s i).setup.a) base.left
  have switchSize : SizeTime x switches :=
    env.left.trans (programCount_time.reindex (fun i => (s i).size))
  have cells : TestTime x (fun i => (field i).prod (field i))
      (fun i p => (w i).matrix p.1 p.2 = true) := TestTime.ofBools h.cells
  have addresses : MapTime x inputs field (fun i j => (w i).address j) := h.addresses
  have lists (b : Bool) : TestTime x (fun i => (inputs i).prod (field i))
      (fun i p => p.2 ∈ (w i).symbols p.1 b) := h.lists b
  have size := fieldSize.pull (fun z : Z => z.1) read
  have timed : TestTime input (fun z => (field z.1).prod (field z.1))
      (fun z p => ((w z.1).programmed z.2).matrix p.1 p.2 = true) := by
    refine TestTime.build _ (size.prod size) ?_
    intro J B _ y t p localEnv cell
    have orig := localEnv.trans (read.reindex t)
    have localSize := fieldSize.pull (fun j => (t j).1) orig
    have row := cell.fst localSize
    have column := cell.snd localSize
    have count := switchSize.pull (fun j => (t j).1) orig
    have keeps : TestTime y (fun j => switches (t j).1)
        (fun j i => (p j).1 = (w (t j).1).address (Fin.castAdd (s (t j).1).size.val i) →
          (p j).2 ∈ (w (t j).1).symbols (Fin.castAdd (s (t j).1).size.val i) ((t j).2 i)) := by
      refine TestTime.build _ count ?_
      intro L C _ v r i fromY pos
      have fromInput := fromY.trans (localEnv.reindex r)
      have fromOrig := fromY.trans (orig.reindex r)
      have localField := fieldSize.pull (fun l => (t (r l)).1) fromOrig
      have fullPos : ValueTime v (fun l => inputs (t (r l)).1)
          (fun l => Fin.castAdd (s (t (r l)).1).size.val (i l)) := pos
      have addr := (addresses.pull (fun l => (t (r l)).1) fromOrig).apply localField fullPos
      have atSwitch := (row.pull r fromY).eq addr
      have pair := fullPos.pair (column.pull r fromY) localField
      have selected := WordTime.ofFn (fun l => (t (r l)).2) i
        (fromInput.trans (program.reindex (t ∘ r))) pos
      have members (b : Bool) := ((lists b).pull (fun l => (t (r l)).1) fromOrig).apply pair
      have member : WordTime v (fun l => [truthBit
          ((p (r l)).2 ∈ (w (t (r l)).1).symbols
            (Fin.castAdd (s (t (r l)).1).size.val (i l)) ((t (r l)).2 (i l)))]) := by
        refine (selected.cond (members true) (members false)).congr (fun _ => rfl) ?_
        intro l
        cases hbit : (t (r l)).2 (i l) <;> simp [Function.comp_def, hbit]
      exact atSwitch.truthImplies member
    refine (((cells.pull (fun j => (t j).1) orig).apply cell).truthAnd (keeps.all count)).congr
      (fun _ => rfl) ?_
    intro j
    apply congrArg (fun proposition : Prop => [truthBit proposition])
    exact propext (((w (t j).1).programmed_matrix (t j).2 (p j).1 (p j).2).symm)
  exact timed.toBools

#print axioms Andreev.Bit.WideFamily.matrix_time

end Andreev.Bit.WideFamily
