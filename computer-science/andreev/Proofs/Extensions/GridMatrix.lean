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
  {acc : ∀ i, (Fin (n i) → Bool) → Prop} {a : ∀ i, ReadableTable (K i) (k i) (acc i)}

structure GridOutputTime (x : I → List A) (z : ∀ i, Numbering (K i))
    (a : ∀ i, ReadableTable (K i) (k i) (acc i)) : Prop where
  cells : TestTime x (fun i => (z i).prod (z i)) (fun i e => (a i).matrix e.1 e.2 = true)
  addr : MapTime x (fun i => Numbering.fin (n i)) z (fun i j => (a i).address j)
  labels : ∀ b, TestTime x (fun i => (Numbering.fin (n i)).prod (z i))
    (fun i e => e.2 ∈ (a i).symbols e.1 b)

theorem GridTime.matrix (h : GridTime x f z g) (sc : GridCircuitTime x c)
    (spec : ∀ i, GridSpec (g i) (c i) (a i)) :
    TestTime x (fun i => (z i).prod (z i)) (fun i e => (a i).matrix e.1 e.2 = true) := by
  have fld := h.tower.field
  have cells : TestTime x (fun i => (z i).prod (z i))
      (fun i e => e.2 ∈ lists (t i) (u i) (c i) e.1) := by
    refine TestTime.build _ (fld.size.prod fld.size) ?_
    intro J B _ y r e env arg
    have tw := h.tower.pull r env
    exact tw.lists (h.scheme.pull r env) (sc.pull r env) (arg.fst tw.field.size)
      (arg.snd tw.field.size)
  have time := fld.paddedRows (U := fun i => (g i).U) (Z := fun i => (g i).Z)
    (S := fun i => lists (t i) (u i) (c i)) h.used h.zero cells
  have eq : (fun i e => (a i).matrix e.1 e.2 = true) =
      (fun i (e : K i × K i) => e.2 ∈ paddedRow (g i).U (g i).Z (lists (t i) (u i) (c i)) e.1) :=
    funext fun i => funext fun e => propext ((spec i).cell _ _)
  rw [eq]
  exact time

#print axioms GridOutputTime
#print axioms GridTime.matrix

end Andreev.Bit
