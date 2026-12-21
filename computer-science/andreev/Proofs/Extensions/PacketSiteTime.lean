import PacketSymbol
import SettingClock
import PacketLists
import VectorRows

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}
  [∀ i, DecidableEq (K i)] {t : ∀ i, Tune (q i)}
  {M : ∀ i, Matrix (V i) (V i) (F i)} {s : ∀ i, Setting (b i) (g i) (t i) (M i)}

variable [Fintype A] (h : SettingClock x v f k s)

theorem SettingClock.siteTest {P : ∀ i, V i → F i → F i → Prop}
    (ht : TestTime x (fun i => (v i).prod ((f i).prod (f i)))
      (fun i p => P i p.1 p.2.1 p.2.2))
    {z w : ∀ i, K i} (hz : ValueTime x k z) (hw : ValueTime x k w) :
    WordTime x (fun i => [truthBit (∀ j, (a i).x j = z i →
      ∃ d c, P i j d c ∧ w i = siteSymbol (g i) (b i) (t i) j (d,c))]) := by
  refine TestTime.all (TestTime.build _ h.nodes.sites ?_) h.nodes.sites
  intro J B _ y u j env hj
  have clock := h.pull u env
  have base := clock.nodes.field.base.size
  have point := clock.nodes.point.apply clock.nodes.field.ext.size hj
  refine (point.eq (hz.pull u env)).truthImplies ?_
  have test : TestTime y (fun l => (f (u l)).prod (f (u l)))
      (fun l dc => P (u l) (j l) dc.1 dc.2 ∧
        w (u l) = siteSymbol (g (u l)) (b (u l)) (t (u l)) (j l) dc) := by
    refine TestTime.build _ (base.prod base) ?_
    intro L C _ input m dc old hdc
    have fld := base.pull m old
    have site := hj.pull m old
    have source := old.trans (env.reindex m)
    have current := clock.pull m old
    have symbol := current.nodes.symbol current.tune site (hdc.fst fld) (hdc.snd fld)
    exact ((ht.pull (u ∘ m) source).apply (site.pair hdc (fld.prod fld))).truthAnd
      (((hw.pull u env).pull m old).eq symbol)
  refine (test.any (base.prod base)).congr (fun _ => rfl) ?_
  intro l
  congr 1
  apply congrArg truthBit
  exact propext ⟨fun ⟨⟨d,c⟩, ok⟩ => ⟨d,c,ok⟩, fun ⟨d,c,ok⟩ => ⟨(d,c),ok⟩⟩

#print axioms Andreev.Bit.SettingClock.siteTest

end Andreev.Bit
