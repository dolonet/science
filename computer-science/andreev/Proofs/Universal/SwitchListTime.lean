import SwitchLists
import ProgramShift
import ExtendValues
import ExternalTime
import RoutePredicate
import SearchNumber

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type}
  {F K X Y D R B : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  [∀ i, Fintype (D i)] [∀ i, Fintype (B i)]
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l m : I → ℕ} {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)}
  {π : ∀ i, B i ↪ R i × Fin (m i)}
  {hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {M : ∀ i, (X i → F i) →ₗ[F i] (X i → F i)}

variable [Fintype A] {k : ∀ i, Numbering (K i)} {b : ∀ i, Numbering (B i)}
    {x : I → List A} {num : Numbering Bit}
    {c : ∀ i, ControlData (S i) (l i) (hk i) (M i) (a i) (π i)}

/-- Decide membership of an arbitrary symbol in a programmed row. -/
theorem ControlTime.lists
    {P : ∀ i, X i → F i → F i → Prop} {u : ∀ i, (c i).switches → Bit}
    (h : ControlTime x k b num c) (field : FieldTime x k)
    (ms : WordTime x (fun i => marks (m i)))
    (ht : TestTime x k (fun i r => r ∈ T i))
    (hp : TestTime x (fun i => (k i).prod (k i))
      (fun i p => p.2 ∈ localLists (S i) squareRoot (requireData (S i) (P i)) p.1))
    (hu : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u) :
    TestTime x (fun i => (k i).prod (k i))
      (fun i p => p.2 ∈ (c i).lists (P i) (u i) p.1) := by
  classical
  have ks := field.size
  have os := h.outside.sizeSubtype ks
  have cs := h.checkSize ks
  have bit := FieldTime.fixedField (x := x) num
  have extend := h.switches.zeroExtend cs bit hu
  refine TestTime.build _ (ks.prod ks) ?_
  intro J B' _ y s p env arg
  have width := ks.pull s env
  have row := arg.fst width
  have symbol := (field.pull s env).symbolCheck (fun j => hk (s j)) (env.trans (ms.reindex s))
    num (ht.pull s env) row (arg.snd width)
  have checks : TestTime y (fun j => checkNumber (k (s j)) (c (s j)).checks)
      (fun j q => q.val.val = (p j).1 →
        symbolCheck (hk (s j)) (T (s j)) (p j).1 (p j).2 =
          zeroExtend (c (s j)).switches (u (s j)) q) := by
    refine TestTime.build _ (cs.pull s env) ?_
    intro L C _ w r q input hq
    have context := input.trans (env.reindex r)
    have outside := (h.checks.pull (s ∘ r) context).subtypeVal (os.pull (s ∘ r) context) hq
    have address := (h.outside.pull (s ∘ r) context).subtypeVal (ks.pull (s ∘ r) context) outside
    have atRow := address.eq (row.pull r input)
    have expected := (extend.pull (s ∘ r) context).apply (bit.size.pull (s ∘ r) context) hq
    have passes := (symbol.pull r input).eq expected
    simpa only [imp_iff_not_or] using atRow.truthNot.truthOr passes
  exact ((hp.pull s env).apply arg).truthAnd (checks.all (cs.pull s env))

#print axioms Andreev.Bit.ControlTime.lists

end Andreev.Bit
