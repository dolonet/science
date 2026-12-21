import GridMatrix

namespace Andreev.Bit

open Andreev.Network

theorem GridOutputTime.flags {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
    {n k : I → ℕ} {acc : ∀ i, (Fin (n i) → Bool) → Prop}
    {t : ∀ i, ReadableTable (K i) (k i) (acc i)}
    (h : GridOutputTime x z t) (field : SizeTime x z)
    (num : SizeTime x (fun i => Numbering.fin (n i))) :
    TestTime x (fun i => (z i).prod (z i)) (fun i e => (t i).matrix e.1 e.2 = false) ∧
    TestTime x (fun i => (z i).prod (z i))
      (fun i e => (t i).matrix e.1 e.2 = true ∧ ∀ j, (t i).address j ≠ e.1) ∧
    ∀ b : Bool, TestTime x (fun i => ((z i).prod (z i)).prod (Numbering.fin (n i)))
      (fun i e => (t i).address e.2 = e.1.1 ∧ e.1.2 ∈ (t i).symbols e.2 b) := by
  refine ⟨?_, ?_, ?_⟩
  · refine TestTime.build _ (field.prod field) ?_
    intro J B _ y s e env arg
    simpa only [Bool.not_eq_true] using ((h.cells.pull s env).apply arg).truthNot
  · refine TestTime.build _ (field.prod field) ?_
    intro J B _ y s e env arg
    have size := field.pull s env
    have row := arg.fst size
    have count := num.pull s env
    have offRow : TestTime y (fun j => Numbering.fin (n (s j)))
        (fun j u => (t (s j)).address u ≠ (e j).1) := by
      refine TestTime.build _ count ?_
      intro L C _ w r u input index
      have source := input.trans (env.reindex r)
      have address := (h.addr.pull (s ∘ r) source).apply (field.pull (s ∘ r) source) index
      exact (address.eq (row.pull r input)).truthNot
    exact ((h.cells.pull s env).apply arg).truthAnd (offRow.all count)
  · intro b
    refine TestTime.build _ ((field.prod field).prod num) ?_
    intro J B _ y s e env arg
    have size := field.pull s env
    have count := num.pull s env
    have cell := arg.fst count
    have index := arg.snd count
    have address := (h.addr.pull s env).apply size index
    have label := ((h.labels b).pull s env).apply (index.pair (cell.snd size) size)
    exact (address.eq (cell.fst size)).truthAnd label

#print axioms Andreev.Bit.GridOutputTime.flags

end Andreev.Bit
