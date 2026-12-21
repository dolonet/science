import LinearPadding
import TraceSum
import PadRows
import StorageForward

namespace Andreev.Bit

theorem FieldTime.linearTest {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {K : I → Type} [∀ i, Field (K i)]
    {z : ∀ i, Numbering (K i)} {p h : I → ℕ} [∀ i, Fact (p i).Prime]
    {C M : ∀ i, Polynomial (K i)}
    (field : FieldTime x z) (hp : WordTime x (fun i => marks (p i)))
    (hh : WordTime x (fun i => marks (h i))) (hq : ∀ i, (z i).size = (p i) ^ (h i))
    (curve : MapTime x z z (fun i a => (C i).eval a))
    (prod : MapTime x z z (fun i a => (M i).eval a)) :
    TestTime x (fun i => (z i).prod (z i))
      (fun i a => a.2 ∈ linearAllowed (p i) (h i) (C i) (M i) a.1) := by
  refine TestTime.build _ (field.size.prod field.size) ?_
  intro J B _ w s a env ha
  have fld := field.pull s env
  have left := ha.fst fld.size
  have right := ha.snd fld.size
  have cp := (curve.pull s env).apply fld.size left
  have mp := (prod.pull s env).apply fld.size left
  have base := env.trans (hp.reindex s)
  have length := env.trans (hh.reindex s)
  have arg := fld.div (fld.mul mp right) (fld.pow cp base)
  have trace := fld.traceSum base length (fun j => hq (s j))
    (fun j => (Fact.out : (p (s j)).Prime).pos) arg
  refine ((cp.eq fld.zero).cond (WordTime.fixed w [true]) (trace.eq fld.zero)).congr
    (fun _ => rfl) ?_
  intro j
  by_cases hz : (C (s j)).eval (a j).1 = 0 <;> simp [linearAllowed, hz, truthBit_iff]

#print axioms FieldTime.linearTest

end Andreev.Bit
