import GateAssemble
import GateSites
import MatrixWireTime
import GoodPairTime
import GridPadTime
import GateRuleTime

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Bit Andreev.Network Andreev.Unroll DG285.Grid

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {n s r cap : I → ℕ}
  {q : ∀ i, Extension (F i) (K i) (r i)} {a : ∀ i, Sites (q i) (Fin (s i))}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)} {t : ∀ i, Tune (q i)}
  {u : ∀ i, F i} {c : ∀ i, Circuit (n i) (s i)}
  {S : ∀ i, Setting (b i) (g i) (t i) (mat (c i) (u i))}
  {Z : ∀ i, Finset (K i)} {acc : ∀ i, (Fin (n i) → Bool) → Prop}
  {T : ∀ i, ReadableTable (K i) (cap i) (acc i)}

open Andreev.Lines

theorem timed_table {m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}
    (ops : ExtensionTime x f k q)
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (size : WordTime x (fun i => marks (s i))) (hs : ∀ i, 2 ≤ s i) (hm : ∀ i, m i ≤ s i)
    (hc : WordTime x (fun i => marks (cap i)))
    (fit : ∀ i, r i * s i ^ 2 ≤ Fintype.card (F i))
    (low : ∀ i, r i * s i ^ 2 ≤ cap i + 1)
    (gap : ∀ i, 2 * s i ^ 2 + 1 ≤ Fintype.card (K i) - cap i) :
    ∃ T : ∀ i, ReadableTable (K i) (cap i) (C i).accepted, SingleTime x k T ∧
      ∀ i j d, ((T i).symbols j d).card = 1 := by
  let c (i : I) := gridPad (C i) (hs i) (hm i)
  have gate : GridCircuitTime x c :=
    ⟨grid_pad_time circuit size hs hm, grid_column_time circuit hs hm⟩
  obtain ⟨a,site⟩ := choose_sites ops size hs fit
  obtain ⟨b,g,t,_,_,solve⟩ := ops.configure (SizeTime.fin size) site
  obtain ⟨u,hu,good⟩ := ops.base.goodPair
    (fun i => (gate_room (q i).length (hs i) (fit i)).1)
  obtain ⟨S,clock⟩ := solve _ (gate.wires ops.base hu)
  exact assemble clock gate hu good (fun i => grid_pad_accepted (C i) (hs i) (hm i))
    hc low gap

#print axioms timed_table

end Andreev.MatrixGate
