import SingleTime
import SwitchRows
import NetTime
import VectorRows

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
  {r n k : I → ℕ} {acc : ∀ i, (Fin (r i + n i) → Bool) → Prop}
  {t : ∀ i, ReadableTable (K i) (k i) (acc i)}
  {σ : ∀ i, Fin (r i) → Bool}

/-- Test an original cell and all its switch restrictions. -/
theorem SingleTime.programmedCells (h : SingleTime x z t) (ks : SizeTime x z)
    (rs : WordTime x (fun i => marks (r i)))
    (bits : WordTime x (fun i => List.ofFn (σ i))) :
    TestTime x (fun i => (z i).prod (z i))
      (fun i p => ((t i).programmed (σ i)).matrix p.1 p.2 = true) := by
  refine TestTime.build _ (ks.prod ks) ?_
  intro J B _ y s p env cell
  have field := ks.pull s env
  have row := cell.fst field
  have column := cell.snd field
  have count := (SizeTime.fin rs).pull s env
  have keeps : TestTime y (fun j => Numbering.fin (r (s j)))
      (fun j i => (p j).1 = (t (s j)).address (Fin.castAdd (n (s j)) i) →
        (p j).2 ∈ (t (s j)).symbols (Fin.castAdd (n (s j)) i) (σ (s j) i)) := by
    refine TestTime.build _ count ?_
    intro L C _ v q i fromY pos
    have fromX := fromY.trans (env.reindex q)
    have localField := ks.pull (s ∘ q) fromX
    have fullPos : ValueTime v (fun l => Numbering.fin (r (s (q l)) + n (s (q l))))
        (fun l => Fin.castAdd (n (s (q l))) (i l)) := pos
    have addr := (h.output.addr.pull (s ∘ q) fromX).apply localField fullPos
    have atSwitch := (row.pull q fromY).eq addr
    have pair := fullPos.pair (column.pull q fromY) localField
    have selected := WordTime.ofFn (fun l => σ (s (q l))) i
      (fromX.trans (bits.reindex (s ∘ q))) pos
    have members (b : Bool) := ((h.output.labels b).pull (s ∘ q) fromX).apply pair
    have member : WordTime v (fun l => [truthBit
        ((p (q l)).2 ∈ (t (s (q l))).symbols
          (Fin.castAdd (n (s (q l))) (i l)) (σ (s (q l)) (i l)))]) := by
      refine (selected.cond (members true) (members false)).congr (fun _ => rfl) ?_
      intro l
      cases hbit : σ (s (q l)) (i l) <;> simp [Function.comp_def, hbit]
    exact atSwitch.truthImplies member
  refine (((h.output.cells.pull s env).apply cell).truthAnd (keeps.all count)).congr
    (fun _ => rfl) ?_
  intro j
  apply congrArg (fun proposition : Prop => [truthBit proposition])
  exact propext (((t (s j)).programmed_matrix (σ (s j)) (p j).1 (p j).2).symm)

/-- Keep the programmed cells and expose only the data addresses and lists. -/
theorem SingleTime.programmedOutput (h : SingleTime x z t) (ks : SizeTime x z)
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (bits : WordTime x (fun i => List.ofFn (σ i))) :
    GridOutputTime x z (fun i => (t i).programmed (σ i)) := by
  have dataSize := SizeTime.fin ns
  have fullSize := SizeTime.fin (rs.add ns)
  have suffix : MapTime x (fun i => Numbering.fin (n i))
      (fun i => Numbering.fin (r i + n i)) (fun i => Fin.natAdd (r i)) := by
    refine MapTime.build _ dataSize fullSize ?_
    intro J B _ y s j env pos
    change WordTime y (fun a => marks ((Fin.natAdd (r (s a)) (j a)).val))
    exact (env.trans (rs.reindex s)).add pos
  refine ⟨h.programmedCells ks rs bits, h.output.addr.comp suffix dataSize fullSize ks, ?_⟩
  intro b
  refine TestTime.build _ (dataSize.prod ks) ?_
  intro J B _ y s p env arg
  have field := ks.pull s env
  have data := arg.fst field
  have row := (suffix.pull s env).apply (fullSize.pull s env) data
  exact ((h.output.labels b).pull s env).apply (row.pair (arg.snd field) field)

#print axioms Andreev.Bit.SingleTime.programmedCells
#print axioms Andreev.Bit.SingleTime.programmedOutput

end Andreev.Bit
