import GateSpec
import GateVectorTime
import GateRuleTime
import PacketListsTime
import GridMatrix
import PadRows
import SingleTime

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

theorem output_time (h : SettingClock x (fun i => Numbering.fin (s i)) f k S)
    (gate : GridCircuitTime x c) (hu : ValueTime x f u)
    (zeros : TestTime x k (fun i z => z ∈ Z i)) (spec : ∀ i, Spec (S i) (Z i) (T i)) :
    GridOutputTime x k T := by
  have ops := h.nodes.field.ext
  have inputs := SizeTime.fin (circuitWord_inputCount_time gate.word)
  refine ⟨?_, ?_, ?_⟩
  · have eq : (fun i (p : K i × K i) => (T i).matrix p.1 p.2 = true) =
        (fun i (p : K i × K i) => p.2 ∈ lists (S i) (Z i) p.1) := by
      funext i p
      rw [(spec i).cells, truthBit_iff]
    rw [eq]
    exact ops.paddedRows h.nodes.rows zeros (h.lists (gate.gateTest h.nodes.field.base hu))
  · have eq : (fun i j => (T i).address j) = (fun i j => address (a i) (c i) j) := by
      funext i j
      rw [(spec i).addr]
    rw [eq]
    refine MapTime.build _ inputs ops.size ?_
    intro J B _ y r j env arg
    have H := h.nodes.pull r env
    exact H.point.apply H.field.ext.size ((gate.pull r env).inputIndex arg)
  · intro d
    refine TestTime.build _ (inputs.prod ops.size) ?_
    intro J B _ y r p env arg
    have H := h.pull r env
    have ext := H.nodes.field.ext
    have base := H.nodes.field.base
    have j := arg.fst ext.size
    have G := gate.pull r env
    have node := G.inputIndex j
    have addr := H.nodes.point.apply ext.size node
    have root := ((ops.rootValues zeros).pull r env).apply ext.size addr
    have markTime := G.mark base j d
    have sym := H.nodes.symbol H.tune node (markTime.fst base.size) (markTime.snd base.size)
    refine ((arg.snd ext.size).eq (ext.mul root sym)).congr (fun _ => rfl) ?_
    intro i
    rw [(spec (r i)).one, Finset.mem_singleton]
    rfl

end Andreev.MatrixGate

#print axioms Andreev.MatrixGate.output_time
