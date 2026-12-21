import GateForward
import GateOutput
import GateZeros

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

theorem assemble (h : SettingClock x (fun i => Numbering.fin (s i)) f k S)
    (gate : GridCircuitTime x c) (hu : ValueTime x f u) (good : ∀ i, Good (u i))
    (eq : ∀ i w, accepted (c i) w ↔ acc i w)
    (hc : WordTime x (fun i => marks (cap i)))
    (low : ∀ i, r i * s i ^ 2 ≤ cap i + 1)
    (gap : ∀ i, 2 * s i ^ 2 + 1 ≤ Fintype.card (K i) - cap i) :
    ∃ T : ∀ i, ReadableTable (K i) (cap i) (acc i), SingleTime x k T ∧
      ∀ i j d, ((T i).symbols j d).card = 1 := by
  obtain ⟨Z,zeros,hd,hk⟩ := choose_zeros h.nodes hc low gap
  choose T spec using fun i => create (S i) (good i) (Z i) (hd i) (hk i) (eq i)
  refine ⟨T,⟨output_time h gate hu zeros spec,?_⟩,?_⟩
  · let E := SingleAccept acc
    let l : E → I := Sigma.fst
    have self := WordTime.self (fun e : E => wordPair (x e.1) (List.ofFn e.2.val))
    have env := self.left
    exact forward_time (h.pull l env) (gate.pull l env) (zeros.pull l env)
      (fun e => spec (l e)) (env.trans (hc.reindex l)) (fun e => hk (l e))
      (fun e => by have := gap (l e); omega) (fun e => e.2) self.right
  · intro i j d
    rw [(spec i).one, Finset.card_singleton]

#print axioms assemble

end Andreev.MatrixGate
