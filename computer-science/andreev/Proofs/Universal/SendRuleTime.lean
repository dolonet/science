import ViewBits
import PathBounds
import LocalSend

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

theorem SiteTime.sendRule (t : SiteTime x s d a r y) {h v : I → ℕ}
    (ht : ∀ i, h i + 1 ≤ d i) (vt : ∀ i, v i < 2^(d i - (h i + 1)))
    (hs : WordTime x (fun i => marks (h i))) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ i, Fin (portWidth (h i))}
    (js : ValueTime x (fun i => Numbering.fin (portWidth (h i))) j) (b : Bool) :
    WordTime x (fun i => [truthBit (Andreev.Bit.sendRule (r i) (y i) (ht i) (vt i) b (j i))]) := by
  let parent := fun i => Andreev.Bit.parentPort (ht i) (vt i) b (j i)
  have readParent (side : Bool) := t.signal (t.layout.parentPort ht vt hs vs js side) false
  have observed := t.childBit (t.layout.childPort ht vt hs vs js b) b false
  have code := (t.code (t.layout.parentPort ht vt hs vs js b) true).toSymbol
  have selects (c : Fin 4) := code.trans (WordTime.symbol _ (fun k => [k == c]))
  have selected : WordTime x (fun i => [sendBit (portWidth_succ (h i))
      (localSlice (r i) (ht i) (vt i) false) (j i) (localCode (y i) (parent i) true)]) := by
    refine ((selects 1).cond (readParent false)
      ((selects 2).cond (readParent true) (WordTime.fixed x [false]))).congr
        (fun _ => rfl) ?_
    intro i
    simp only [sendBit, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> rfl
  exact observed.two selected (fun l r => truthBit (l = r))

end Andreev.Bit

#print axioms Andreev.Bit.SiteTime.sendRule
