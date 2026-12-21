import ViewBits
import NetWireTime
import WordCompare

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

private theorem SiteTime.opAt (t : SiteTime x s d a r y) {u v : I → Bool}
    (hu : WordTime x (fun i => [u i])) (hv : WordTime x (fun i => [v i])) :
    WordTime x (fun i => [localOp (y i) (u i) (v i)]) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have pair := two.prod t.layout.signalSize
  have args := (hu.toValue Numbering.bool).pair (hv.toValue Numbering.bool) two
  exact (t.view.apply two
    (ValueTime.inr pair (ValueTime.inr one (ValueTime.inr pair args)))).toSymbol

private theorem SiteTime.rootReturn (t : SiteTime x s d a r y)
    (j : ∀ i, Fin (portWidth (d i)))
    (block : WordTime x (fun i => marks ((j i).val / 4)))
    (b : ℕ) (hb : b < 4) :
    WordTime x (fun i => [localSignal (r i)
      (Lane.root ⟨4 * ((j i).val / 4) + b, by
        have h := (j i).isLt
        unfold portWidth at *
        omega⟩) true]) := by
  refine t.signal (t.layout.root (fun i => ⟨4 * ((j i).val / 4) + b, ?_⟩) ?_) true
  · have h := (j i).isLt
    unfold portWidth at *
    omega
  · exact ((WordTime.fixed x (marks 4)).mul block).add (WordTime.fixed x (marks b))

theorem SiteTime.rootRule (t : SiteTime x s d a r y) {j : ∀ i, Fin (portWidth (d i))}
    (js : ValueTime x (fun i => Numbering.fin (portWidth (d i))) j) :
    WordTime x (fun i => [truthBit (Andreev.Bit.rootRule (s i) (r i) (y i) (j i))]) := by
  have pos : WordTime x (fun i => marks (j i).val) := js
  have lane := t.layout.root j pos
  have four := WordTime.fixed x (marks 4)
  have block := pos.div four
  have port := pos.mod four
  have zero := WordTime.fixed x [false]
  have data := (port.equal (WordTime.fixed x (marks 0))).cond t.input zero
  have gate := t.opAt (t.rootReturn j block 0 (by decide)) (t.rootReturn j block 1 (by decide))
  have output := (port.equal (WordTime.fixed x (marks 2))).cond gate zero
  have internal := (port.lt (WordTime.fixed x (marks 2))).cond (t.signal lane true) output
  have source : WordTime x (fun i => [rootSource (fun _ : Fin (s i) => localInput (y i))
      (fun _ => localOp (y i)) (fun k => localSignal (r i) (Lane.root k) true) (j i)]) := by
    refine ((block.lt t.layout.bound).cond data internal).congr (fun _ => rfl) ?_
    intro i
    by_cases h : (j i).val / 4 < s i
    · by_cases h0 : (j i).val % 4 = 0 <;> simp [rootSource, h, h0]
    · by_cases h1 : (j i).val % 4 < 2
      · simp [rootSource, h, h1]
      · by_cases h2 : (j i).val % 4 = 2 <;> simp [rootSource, h, h1, h2]
  exact (t.signal lane false).two source (fun l r => truthBit (l = r))

end Andreev.Bit

#print axioms Andreev.Bit.SiteTime.rootRule
