import GridSpec
import GridListsTime
import PadRows

namespace Andreev.Bit

open Andreev.Lines DG285.Plane Andreev.Unroll Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Tower (F i) (K i)} {n s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {g : ∀ i, KeptGrid (t i) (u i) (k i)} {c : ∀ i, DG285.Grid.Circuit (n i) (s i)}

theorem GridTime.diagonal (h : GridTime x f z g) (sc : GridCircuitTime x c) :
    MapTime x (fun i => Numbering.fin (n i)) z (fun i j => address (t i) (u i) (c i) j) := by
  refine MapTime.build _ (SizeTime.fin (circuitWord_inputCount_time sc.word))
    h.tower.field.size ?_
  intro J B _ y r a env arg
  have scheme := h.scheme.pull r env
  have tower := h.tower.pull r env
  have node := circuitWord_inputAddress_time ((sc.pull r env).word) a arg
  exact tower.pt (scheme.left.apply tower.base node) (scheme.right.apply tower.base node)

theorem GridTime.symbols (h : GridTime x f z g) (sc : GridCircuitTime x c) (b : Bool) :
    MapTime x (fun i => Numbering.fin (n i)) z (fun i j => gridSymbol (g i) (c i) j b) := by
  refine MapTime.build _ (SizeTime.fin (circuitWord_inputCount_time sc.word))
    h.tower.field.size ?_
  intro J B _ y r a env arg
  have grid := h.pull r env
  have tower := grid.tower
  have point := ((h.diagonal sc).pull r env).apply tower.field.size arg
  have scale := (tower.field.rootValues grid.zero).apply tower.field.size point
  have label := tower.pair (grid.scheme.bit b) (grid.scheme.record ⟨false, false, b⟩)
  exact tower.field.mul scale label

#print axioms GridTime.diagonal
#print axioms GridTime.symbols

end Andreev.Bit
