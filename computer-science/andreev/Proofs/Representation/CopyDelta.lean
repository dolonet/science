import InputPlacement
import CopyColors
import Colorings

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Andreev.CubicFiber

variable {V E D K : Type} [Field K] [Fintype K] {H : Graph V E D} {k : ℕ}

abbrev PlacedGraph.atAnchor (p : PlacedGraph H K k) : p.T := p.copy.place H.anchor

noncomputable abbrev PlacedGraph.space (p : PlacedGraph H K k) :=
  LinearMap.range (pull p.left.i) ⊔ LinearMap.range (pull p.right.i)

def PlacedGraph.delta (p : PlacedGraph H K k) (f : V → ZMod 3) (t : p.T) : ZMod 3 :=
  f (p.copy.owner (.inr (p.right.i t))) - f (p.copy.owner (.inl (p.left.i t)))

variable [DecidableEq V]

def PlacedGraph.pin (p : PlacedGraph H K k) : ZMod 3 := p.copy.pinR - p.copy.pinL

theorem PlacedGraph.pin_ne (p : PlacedGraph H K k) : p.pin ≠ 0 :=
  sub_ne_zero.mpr p.copy.orientedEquiv.1.symm

abbrev PlacedGraph.Passing (p : PlacedGraph H K k) :=
  {δ : Pinned p.space p.atAnchor p.pin // ∀ t, p.copy.test t (outcome (δ.val t))}

/-- The pinned labeling is given by the actual signed differences, even on reversed
comparisons. The Boolean reading at every original edge is orientation independent. -/
theorem PlacedGraph.deltaEquiv (p : PlacedGraph H K k) :
    ∃ G : {f // H.Passes f} ≃ p.Passing,
      (∀ f, (G f).val.val = p.delta f.val) ∧
        ∀ f e, outcome ((G f).val.val (p.copy.place e)) = H.hit f.val e := by
  obtain ⟨_,E,colors,reads⟩ := p.copy.orientedEquiv
  obtain ⟨F,formula,bits⟩ := Andreev.Comparison.deltaEquiv p.left.i p.right.i
    p.atAnchor p.copy.pinL p.copy.pinR p.copy.connected p.copy.test
  refine ⟨E.trans F,?_,fun f e => (bits (E f) _).trans (reads f e)⟩
  intro f
  funext t
  exact (formula (E f) t).trans (by rw [colors]; rfl)

#print axioms PlacedGraph.atAnchor
#print axioms PlacedGraph.space
#print axioms PlacedGraph.delta
#print axioms PlacedGraph.pin
#print axioms PlacedGraph.pin_ne
#print axioms PlacedGraph.Passing
#print axioms PlacedGraph.deltaEquiv

end Andreev.Bit
