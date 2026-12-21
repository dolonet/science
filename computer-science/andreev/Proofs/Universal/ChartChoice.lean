import ReflectionList
import TimedAction
import TimedChart
import TimedChange
import RationalRows

namespace Andreev.Bit

open Andreev.Two

private theorem fixed_chart {F X J : Type} [Field F] (u : X ↪ Option F)
    (r : J → Reflection F) (o : Option F)
    (ok : (∀ a, u a ≠ o) ∧ (∀ b a, (r b).act (u a) ≠ o)) :
    ∃ c : SiteChart u r, c.pole = o := by
  have affine (z : Option F) (hz : z ≠ o) : ∃ t, chart o z = some t := by
    cases e : chart o z with
    | none => exact (hz ((chart o).injective (e.trans (chart_pole o).symm))).elim
    | some t => exact ⟨_,rfl⟩
  choose h hs using fun a => affine (u a) (ok.1 a)
  choose g gs using fun j a => affine ((r j).act (u a)) (ok.2 j a)
  have inj : Function.Injective h := by
    intro a b eq
    exact u.injective ((chart o).injective (by rw [hs,hs,eq]))
  exact ⟨⟨o,⟨h,inj⟩,g,hs,gs⟩,rfl⟩

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {F X J : I → Type} [∀ i, Field (F i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {u : ∀ i, X i ↪ Option (F i)} {r : ∀ i, J i → Reflection (F i)}

structure ChartTime (x : I → List A) (e : ∀ i, Numbering (X i))
    (j : ∀ i, Numbering (J i)) (f : ∀ i, Numbering (F i))
    (c : ∀ i, SiteChart (u i) (r i)) : Prop where
  pole : ValueTime x (fun i => (f i).option) (fun i => (c i).pole)
  site : MapTime x e f (fun i a => (c i).site a)
  image : MapTime x (fun i => (j i).prod (e i)) f (fun i a => (c i).image a.1 a.2)
  flip : ReflectionList x j f (fun i => (c i).flip)

theorem FieldTime.chooseChart [∀ i, Fintype (F i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
    (h : FieldTime x f) (xs : SizeTime x e) (js : SizeTime x j)
    (hu : MapTime x e (fun i => (f i).option) (fun i a => u i a))
    (hr : ReflectionList x j f r)
    (room : ∀ i, (Fintype.card (J i) + 1) * Fintype.card (X i) ≤ Fintype.card (F i)) :
    ∃ c : ∀ i, SiteChart (u i) (r i), ChartTime x e j f c := by
  let ok (i : I) (o : Option (F i)) :=
    (∀ a, u i a ≠ o) ∧ (∀ b a, (r i b).act (u i a) ≠ o)
  have existsPole (i : I) : ∃ o, ok i o :=
    avoid_images (u i) (fun b => (r i b).act) (room i)
  have test : TestTime x (fun i => (f i).option) ok := by
    refine TestTime.build _ h.size.option ?_
    intro T B _ y s o env ho
    have fst : TestTime y (fun t => e (s t)) (fun t a => u (s t) a ≠ o t) := by
      refine TestTime.build _ (xs.pull s env) ?_
      intro V C _ z w a sub ha
      have hw := sub.trans (env.reindex w)
      exact (((hu.pull (s ∘ w) hw).apply (h.size.option.pull _ hw) ha).eq (ho.pull w sub)).truthNot
    have snd : TestTime y (fun t => j (s t))
        (fun t b => ∀ a, (r (s t) b).act (u (s t) a) ≠ o t) := by
      refine TestTime.build _ (js.pull s env) ?_
      intro V C _ z w b sub hb
      have hw := sub.trans (env.reindex w)
      have action := (hr.pull (s ∘ w) hw).apply (h.size.pull _ hw) hb
      refine TestTime.all (TestTime.build _ (xs.pull (s ∘ w) hw) ?_) (xs.pull _ hw)
      intro W D _ p v a top ha
      have hv := top.trans (hw.reindex v)
      have field := h.pull (s ∘ w ∘ v) hv
      have addr := (hu.pull (s ∘ w ∘ v) hv).apply field.size.option ha
      exact (((action.pull v top).act field addr).eq (ho.pull (w ∘ v) (top.trans (sub.reindex v)))).truthNot
    exact (fst.all (xs.pull s env)).truthAnd (snd.all (js.pull s env))
  let o i := (f i).option.first (ok i) (existsPole i)
  choose c hc using fun i => fixed_chart (u i) (r i) (o i)
    ((f i).option.first_spec (ok i) (existsPole i))
  have pole : ValueTime x (fun i => (f i).option) (fun i => (c i).pole) := by
    simp only [hc]
    exact test.first h.size.option existsPole
  refine ⟨c,pole,MapTime.build _ xs h.size ?_,MapTime.build _ (js.prod xs) h.size ?_,
    ReflectionList.build _ js h.size ?_⟩
  · intro T B _ y s a env ha
    have field := h.pull s env
    apply ValueTime.ofSome
    simp only [← SiteChart.finite]
    exact field.chart (pole.pull s env) ((hu.pull s env).apply field.size.option ha)
  · intro T B _ y s a env ha
    have field := h.pull s env
    have action := (hr.pull s env).apply field.size (ha.fst (xs.pull s env))
    have addr := (hu.pull s env).apply field.size.option (ha.snd (xs.pull s env))
    apply ValueTime.ofSome
    simp only [← SiteChart.neighbor]
    exact field.chart (pole.pull s env) (action.act field addr)
  · intro T B _ y s a env ha
    exact ((hr.pull s env).apply (h.size.pull s env) ha).change (h.pull s env) (pole.pull s env)

#print axioms ChartTime
#print axioms FieldTime.chooseChart

end Andreev.Bit
