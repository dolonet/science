import OddDigitTime
import OddRadixTime
import OddViewTime
import AllRules
import FixedTests

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}
  {a : ∀ i, PackSite (d i)} {w : ∀ i, Panel (d i)} {v y : ∀ i, F i}

theorem Clock.readBits (h : Clock x f g) {r : ∀ i, SiteRecord (d i)}
    (arg : ValueTime x (fun i => recordIndex (d i)) r) :
    MapTime x (fun i => Andreev.Bit.signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => r i q.1 q.2) := by
  simpa only [Equiv.apply_symm_apply] using record_time h.layout h.recordSize
    (n := fun i => (recordEquiv (d i)).symm (r i)) arg

theorem Clock.inputTest (h : Clock x f g) (hv : ValueTime x f v) (hy : ValueTime x f y) :
    WordTime x (fun i => [truthBit ((∃ b : Bool, v i = (b.toNat : F i)) ∧ y i = 0)]) := by
  refine WordTime.truthAnd ?_ (hy.eq h.ops.zero)
  exact WordTime.anyFixed fun b => hv.eq (h.bitTime (m := fun _ => b) (WordTime.fixed x [b]))

theorem Clock.blockTest (h : Clock x f g) (big : ∀ i, 2*s i < 2^d i)
    (arg : ValueTime x (fun i => siteNumber (d i)) a)
    (panel : MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool)
      (fun i => w i (a i))) (hv : ValueTime x f v) (hy : ValueTime x f y) :
    WordTime x (fun i => [truthBit (checkLocal (big i) (w i) (.inr (a i)) (v i) (y i))]) := by
  let pack := fun i => (recordIndex (d i)).prod ((recordIndex (d i)).prod (recordIndex (d i)))
  have count : SizeTime x pack := h.recordSize.prod (h.recordSize.prod h.recordSize)
  let valid := fun i (z : SiteRecord (d i) × SiteRecord (d i) × SiteRecord (d i)) =>
    ∃ b : Bool, v i = code z.1 ∧ y i = bundle z.2.1 z.2.2 b ∧
      SiteRule (big i) (a i) z.1 (fun j => xor (makeView z.2.1 z.2.2 b j) (w i (a i) j))
  have test : TestTime x pack valid := by
    refine TestTime.build valid count ?_
    intro J B _ u t z env hz
    have c := h.pull t env
    have n := c.recordSize
    have own := hz.fst (n.prod n)
    have left := (hz.snd (n.prod n)).fst n
    have right := (hz.snd (n.prod n)).snd n
    refine WordTime.anyFixed ?_
    intro b
    have bit := WordTime.fixed u [b]
    have view := view_time c.layout (c.readBits left) (c.readBits right) (m := fun _ => b) bit
    have st : SiteTime u (s ∘ t) (d ∘ t) (fun j => a (t j)) (fun j => (z j).1)
        (fun j q => xor (makeView (z j).2.1 (z j).2.2 b q) (w (t j) (a (t j)) q)) :=
      ⟨c.layout,arg.pull t env,c.readBits own,panel_xor_time c.layout view (panel.pull t env)⟩
    exact ((hv.pull t env).eq (c.codeTime own)).truthAnd
      (((hy.pull t env).eq (c.bundleTime left right (m := fun _ => b) bit)).truthAnd
        (st.check (fun j => big (t j))))
  refine (test.any count).congr (fun _ => rfl) ?_
  intro i
  simp only [valid, Prod.exists, checkLocal]

#print axioms Clock.readBits
#print axioms Clock.inputTest
#print axioms Clock.blockTest

end Andreev.OddPack
