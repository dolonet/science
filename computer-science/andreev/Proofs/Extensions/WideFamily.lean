import PointField
import OpenMatrix

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll Andreev.Projection DG285.Membership.FieldInput Polynomial

/-- A universal instance with no circuit or program supplied. -/
structure WideFamily (u : UniversalFamily) where
  size : CircuitSize
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  below : k < Q f
  room : (48504000000 : ℝ) * u.gates size * Real.logb 2 (Q f) ≤
    min (k : ℝ) (Real.sqrt (Q f))

attribute [instance] WideFamily.hp WideFamily.irr

namespace WideFamily

variable {u : UniversalFamily}

def setup (i : WideFamily u) : WideInput :=
  WideInput.ofCircuit i.f i.monic (u.gates i.size) i.k (u.circuit i.size)
    (i.size.property.trans (u.lower i.size)) le_rfl i.below i.room

noncomputable def word (i : WideFamily u) :=
  wordPair (sizeWord i.size)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (marks i.k)))

noncomputable def supplied (i : WideFamily u) (U : Finset (AdjoinRoot i.f)) :=
  withRows i.word i.setup.a.number U

abbrev Program (i : WideFamily u) := Fin (programCount i.size) → Bool

abbrev Table (i : WideFamily u) :=
  ReadableTable (AdjoinRoot i.f) i.k (u.circuit i.size).accepted

variable {I : Type*} {A : Type}

abbrev Accept (s : I → WideFamily u) :=
  (j : I) × (σ : (s j).Program) ×
    {x : Fin (s j).size.val → Bool // (u.circuit (s j).size).accepted (Fin.append σ x)}

abbrev Fit (s : I → WideFamily u) (w : ∀ i, (s i).Table) :=
  (j : I) × (σ : (s j).Program) ×
    {P : BoundedPolynomial (AdjoinRoot (s j).f) (s j).k //
      ∀ a, ((w j).programmed σ).matrix a (P.val.eval a) = true}

noncomputable def encodeWord (x : I → List A) {s : I → WideFamily u} (z : Accept s) :=
  wordPair (x z.1) (wordPair (List.ofFn z.2.1) (List.ofFn z.2.2.val))

noncomputable def decodeWord (x : I → List A) {s : I → WideFamily u} {w : ∀ i, (s i).Table}
    (z : Fit s w) :=
  wordPair (x z.1) (wordPair (List.ofFn z.2.1)
    (bitTape (index (s z.1).f (s z.1).monic) z.2.2.val))

theorem inputs (i : WideFamily u) : programCount i.size + i.size.val ≤ Q i.f :=
  i.setup.a.inputs_le


end WideFamily
#print axioms WideFamily.setup
#print axioms WideFamily.inputs

end Andreev.Bit
