import TraceDecode
import TraceProgramTime

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll Andreev.Projection

/-- One table and compiler for a given field, degree cap and circuit budget. -/
structure TraceSolution (K : Type) [Field K] [Algebra Bit K] (s k : ℕ) where
  W : Type
  index : Numbering W
  accepts : (W → Bit) → (Fin s → Bool) → Prop
  table : TraceTable K W s k accepts
  compile : ∀ {n g : ℕ}, RawCircuit n g → g ≤ s → W → Bit
  correct : ∀ {n g : ℕ} (C : RawCircuit n g) (hg : g ≤ s) (hn : n ≤ s) x,
    accepts (compile C hg) x ↔ C.accepted (fun j => x (Fin.castLE hn j)) ∧
      ∀ j : Fin s, n ≤ j.val → x j = false

namespace TraceSolution

variable {K : Type} [Field K] [Algebra Bit K] {s k : ℕ} (r : TraceSolution K s k)

def Small (B : ℕ) : Prop :=
  ∀ u, ∃ g ≤ B*s, ∃ C : RawCircuit s g, ∀ x, C.accepted x ↔ r.accepts u x

abbrev Fit (u : r.W → Bit) :=
  {P : BoundedPolynomial K k // ∀ a, P.val.eval a ∈ r.table.rows u a}

end TraceSolution

universe u

variable {I : Type u} {A : Type} {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {s cap : I → ℕ}

/-- The extra word can contain a circuit, a program and input, or a fitting
polynomial. All operations use the same table and numbering. -/
structure TraceOrder (x : I → List A) (k : ∀ i, Numbering (K i)) (num : Numbering Bit)
    (r : ∀ i, TraceSolution (K i) (s i) (cap i)) : Prop where
  listing : TraceListing x k (fun i => (r i).index) num (fun i => (r i).table)
  program : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (a : J → I)
    {n g : J → ℕ} (C : ∀ j, RawCircuit (n j) (g j)) (fit : ∀ j, g j ≤ s (a j)),
    WordTime y (fun j => x (a j)) → WordTime y (fun j => circuitWord (C j)) →
    MapTime y (fun j => (r (a j)).index) (fun _ => num)
      (fun j => (r (a j)).compile (C j) (fit j))
  encode : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (a : J → I)
    (p : ∀ j, (r (a j)).W → Bit) (v : ∀ j, {b // (r (a j)).accepts (p j) b}),
    WordTime y (fun j => x (a j)) →
    MapTime y (fun j => (r (a j)).index) (fun _ => num) p →
    TestTime y (fun j => Numbering.fin (s (a j))) (fun j i => (v j).val i = true) →
    WordTime y (fun j => bitTape (k (a j)).elem (((r (a j)).table.equiv (p j)).symm (v j)).val)
  decode : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (a : J → I)
    (p : ∀ j, (r (a j)).W → Bit) (V : ∀ j, (r (a j)).Fit (p j)),
    WordTime y (fun j => x (a j)) → WordTime y (fun j => bitTape (k (a j)).elem (V j).val) →
    TestTime y (fun j => Numbering.fin (s (a j)))
      (fun j i => ((r (a j)).table.equiv (p j) (V j)).val i = true)

#print axioms TraceSolution
#print axioms TraceSolution.Small
#print axioms TraceOrder

end Andreev.Bit
