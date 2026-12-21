import GridMatrix
import GridLabelsTime

namespace Andreev.Bit

open Andreev.Lines DG285.Plane Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Tower (F i) (K i)} {n s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {g : ∀ i, KeptGrid (t i) (u i) (k i)} {c : ∀ i, DG285.Grid.Circuit (n i) (s i)}
  {acc : ∀ i, (Fin (n i) → Bool) → Prop} {a : ∀ i, ReadableTable (K i) (k i) (acc i)}

theorem GridTime.output (h : GridTime x f z g) (sc : GridCircuitTime x c)
    (spec : ∀ i, GridSpec (g i) (c i) (a i)) : GridOutputTime x z a := by
  have number := h.tower.field.size
  have count := SizeTime.fin (Andreev.Unroll.circuitWord_inputCount_time sc.word)
  refine ⟨h.matrix sc spec, ?_, ?_⟩
  · have eq : (fun i j => (a i).address j) =
        (fun i j => address (t i) (u i) (c i) j) := by
      funext i j
      rw [(spec i).addr]
    rw [eq]
    exact h.diagonal sc
  · intro b
    refine TestTime.build _ (count.prod number) ?_
    intro J B _ y r e env arg
    have sz := number.pull r env
    have value := ((h.symbols sc b).pull r env).apply sz (arg.fst sz)
    refine ((arg.snd sz).eq value).congr (fun _ => rfl) ?_
    intro j
    exact congrArg (fun p => [truthBit p]) (propext ((spec (r j)).label _ _ _).symm)

#print axioms GridTime.output

end Andreev.Bit
