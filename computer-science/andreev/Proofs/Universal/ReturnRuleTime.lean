import ViewBits
import PathBounds
import LocalReturn
import FiniteBranch

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

theorem SiteTime.nodeRule (t : SiteTime x s d a r y) {h v : I → ℕ}
    (ht : ∀ i, h i + 1 ≤ d i) (vt : ∀ i, v i < 2^(d i - (h i + 1)))
    (hs : WordTime x (fun i => marks (h i))) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ i, Fin (portWidth (h i + 1))}
    (js : ValueTime x (fun i => Numbering.fin (portWidth (h i + 1))) j) :
    WordTime x (fun i => [truthBit (Andreev.Bit.nodeRule (r i) (y i) (ht i) (vt i) (j i))]) := by
  let k := fun i => halfIndex (portWidth_succ (h i)) (j i)
  have two := WordTime.fixed x (marks 2)
  have pos : WordTime x (fun i => marks (j i).val) := js
  have ks : ValueTime x (fun i => Numbering.fin (portWidth (h i))) k := pos.div two
  have port := t.layout.atPort ht vt (hs.add (WordTime.fixed x (marks 1))) vs js
  have src := t.signal (t.layout.parentPort ht vt hs vs ks false) false
  have child (b : Bool) := t.childBit (t.layout.childPort ht vt hs vs ks b) b true
  have code := (t.code port false).toSymbol
  have parity := (pos.mod two).equal (WordTime.fixed x (marks 1))
  have fromParent := code.two parity (fun c odd => (c == 1) && odd)
  have fromChild (c : Fin 4) :=
    code.trans (WordTime.symbol _ (fun b => [b == c]))
  have result := fromParent.cond src ((fromChild 2).cond (child false)
    ((fromChild 3).cond (child true) (WordTime.fixed x [false])))
  have value : WordTime x (fun i =>
      [returnBit (portWidth_succ (h i)) (localSlice (r i) (ht i) (vt i) false)
        (localChild (y i) (ht i) (vt i) true) (j i)
        (localCode (y i) (atLane (ht i) (vt i) (j i)) false)]) := by
    refine result.congr (fun _ => rfl) ?_
    intro i
    simp only [returnBit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> rfl
  exact (t.signal port true).two value (fun l r => truthBit (l = r))

private theorem SiteTime.leafCode (t : SiteTime x s d a r y) {v : I → ℕ}
    (vt : ∀ i, v i < 2^(d i - 0)) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ _i : I, Fin (portWidth 0)}
    (js : ValueTime x (fun _ => Numbering.fin (portWidth 0)) j) (c : Fin 4) :
    WordTime x (fun i =>
      [leafBit (localSlice (r i) (Nat.zero_le (d i)) (vt i) false) (j i) c]) := by
  have zero := WordTime.fixed x [false]
  by_cases hc : 1 ≤ c.val
  · let k : Fin 4 := ⟨c.val - 1, by omega⟩
    have pos : WordTime x (fun i => marks (j i).val) := js
    have addr : ValueTime x (fun _ => Numbering.fin (portWidth 0)) (fun _ => k) :=
      WordTime.fixed x (marks k.val)
    have src := t.signal (t.layout.atPort (fun i => Nat.zero_le (d i)) vt
      (WordTime.fixed x (marks 0)) vs addr) false
    refine (((WordTime.fixed x (marks c.val)).le pos).cond src zero).congr
      (fun _ => rfl) ?_
    intro i
    by_cases hj : c.val ≤ (j i).val <;> simp [leafBit, hc, hj]; rfl
  · exact zero.congr (fun _ => rfl) (fun _ => by simp [leafBit, hc])

theorem SiteTime.leafRule (t : SiteTime x s d a r y) {v : I → ℕ}
    (vt : ∀ i, v i < 2^(d i - 0)) (vs : WordTime x (fun i => marks (v i)))
    {j : ∀ _i : I, Fin (portWidth 0)}
    (js : ValueTime x (fun _ => Numbering.fin (portWidth 0)) j) :
    WordTime x (fun i => [truthBit (Andreev.Bit.leafRule (r i) (y i) (vt i) (j i))]) := by
  have port := t.layout.atPort (fun i => Nat.zero_le (d i)) vt
    (WordTime.fixed x (marks 0)) vs js
  let code := fun i => localCode (y i) (atLane (Nat.zero_le (d i)) (vt i) (j i)) false
  have value : WordTime x (fun i =>
      [leafBit (localSlice (r i) (Nat.zero_le (d i)) (vt i) false) (j i) (code i)]) :=
    (t.code port false).toSymbol.finiteCases (fun c =>
      ((t.leafCode vt vs js c).reindex Subtype.val).congr (fun _ => rfl)
        (fun i => by rw [show code i.val = c from i.property]))
  exact (t.signal port true).two value (fun l r => truthBit (l = r))

#print axioms Andreev.Bit.SiteTime.nodeRule
#print axioms Andreev.Bit.SiteTime.leafRule

end Andreev.Bit
