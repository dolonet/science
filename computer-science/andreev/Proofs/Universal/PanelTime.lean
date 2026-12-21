import SelectorDigits
import TopDigits
import SumTests

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {σ : ∀ i, Setting (s i) (d i)}

theorem LayoutTime.siteSize (t : LayoutTime x s d) :
    SizeTime x (fun i => siteNumber (d i)) := t.blocks.mul (WordTime.fixed x (marks 64))

theorem LayoutTime.placeSize (t : LayoutTime x s d) :
    SizeTime x (fun i => placeNumber (d i)) :=
  ((t.depth.div (WordTime.fixed x (marks 64))).add (WordTime.fixed x (marks 1))).mul
    (WordTime.fixed x (marks 4))

theorem LayoutTime.panelSize (t : LayoutTime x s d) :
    SizeTime x (fun i => panelNumber (d i)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have pair := two.prod (t.placeSize.prod two)
  exact pair.sum (one.sum (pair.sum (two.prod two)))

theorem LayoutTime.panelDigits (t : LayoutTime x s d)
    (setting : TestTime x (fun i => programNumber (s i) (d i))
      (fun i j => σ i (slot (s i) (d i) j) = true)) :
    TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
      (fun i p => writePanel (σ i) p.1 p.2 = true) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have bit := t.placeSize.prod two
  have pair := two.prod bit
  have tail := pair.sum (two.prod two)
  refine TestTime.joinRight _ t.siteSize pair (one.sum tail) ?_ ?_
  · refine TestTime.build _ (t.siteSize.prod pair) ?_
    intro J B _ y r a _ _
    exact WordTime.fixed y [truthBit (false = true)]
  refine TestTime.joinRight _ t.siteSize one tail ?_ ?_
  · refine TestTime.build _ (t.siteSize.prod one) ?_
    intro J B _ y r a _ _
    exact WordTime.fixed y [truthBit (false = true)]
  refine TestTime.joinRight _ t.siteSize pair (two.prod two) ?_ ?_
  · refine TestTime.build _ (t.siteSize.prod pair) ?_
    intro J B _ y r a env arg
    have high := (arg.snd (pair.pull r env)).fst (bit.pull r env)
    have rest := (arg.snd (pair.pull r env)).snd (bit.pull r env)
    have key := (arg.fst (pair.pull r env)).pair rest (bit.pull r env)
    refine high.toSymbol.finiteCases ?_
    intro b
    have table := (t.selectorDigits setting b).pull r env
    refine ((table.apply key).reindex Subtype.val).congr (fun _ => rfl) ?_
    intro j
    simp only [writePanel, j.property]
  · refine TestTime.build _ (t.siteSize.prod (two.prod two)) ?_
    intro J B _ y r a env arg
    have width := (two.prod two).pull r env
    have key := arg.fst width
    refine (arg.snd width).toSymbol.finiteCases ?_
    intro bits
    have table := (t.topDigits setting bits.1 bits.2).pull r env
    refine ((table.apply key).reindex Subtype.val).congr (fun _ => rfl) ?_
    intro j
    simp only [j.property]

#print axioms LayoutTime.siteSize
#print axioms LayoutTime.placeSize
#print axioms LayoutTime.panelSize
#print axioms LayoutTime.panelDigits

end Andreev.Bit
