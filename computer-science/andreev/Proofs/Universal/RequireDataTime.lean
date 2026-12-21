import RootLists
import ListClock

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {d : ∀ i, Numbering (D i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}

/-- Decide the site predicate with a zero second coordinate required at data sites. -/
theorem TestTime.requireData {P : ∀ i, X i → F i → F i → Prop}
    (xs : SizeTime x e) (ds : SizeTime x d) (base : FieldTime x f)
    (data : MapTime x d e (fun i j => (S i).site (.inl j)))
    (hp : TestTime x (fun i => (e i).prod ((f i).prod (f i)))
      (fun i p => P i p.1 p.2.1 p.2.2)) :
    TestTime x (fun i => (e i).prod ((f i).prod (f i)))
      (fun i p => Andreev.Two.requireData (S i) (P i) p.1 p.2.1 p.2.2) := by
  classical
  refine TestTime.build _ (xs.prod (base.size.prod base.size)) ?_
  intro J B _ y s p env arg
  have sites := xs.pull s env
  have field := base.pull s env
  have site := arg.fst (field.size.prod field.size)
  have second := (arg.snd (field.size.prod field.size)).snd field.size
  have dataTest : TestTime y (fun j => d (s j))
      (fun j a => (S (s j)).site (.inl a) = (p j).1) := by
    refine TestTime.build _ (ds.pull s env) ?_
    intro L C _ w r a input ha
    exact (((data.pull s env).pull r input).apply (sites.pull r input) ha).eq
      (site.pull r input)
  have hasData := dataTest.any (ds.pull s env)
  have zero := second.eq field.zero
  have passes := (hp.pull s env).apply arg
  simpa only [Andreev.Two.requireData, Andreev.Two.IsData, imp_iff_not_or] using
    passes.truthAnd (hasData.truthNot.truthOr zero)

#print axioms Andreev.Bit.TestTime.requireData

end Andreev.Bit
