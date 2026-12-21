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

/-- Decide the three auxiliary list conditions at a supplied address and symbol. -/
theorem SettingClock.auxTest {z w : ∀ i, K i}
    (hz : ValueTime x k z) (hw : ValueTime x k w) :
    WordTime x (fun i => [truthBit
      ((z i ∈ (g i).A → (∀ j, (a i).x j ≠ z i) → (q i).σ (w i) = w i) ∧
        (∀ j, (b i).t j = z i → (t i).line (w i)) ∧
        (∀ j, (b i).w j = z i → (t i).test ((s i).l j) (w i)))]) := by
  have sites := h.nodes.sites
  have width := h.nodes.field.ext.size
  have pairs := sites.prod sites
  have misses : TestTime x v (fun i j => (a i).x j ≠ z i) := by
    refine TestTime.build _ sites ?_
    intro U C _ word u j env hj
    exact (((h.nodes.point.pull u env).apply (width.pull u env) hj).eq
      (hz.pull u env)).truthNot
  have starts : TestTime x (fun i => (v i).prod (v i))
      (fun i j => (b i).t j = z i → (t i).line (w i)) := by
    refine TestTime.build _ pairs ?_
    intro U C _ word u j env hj
    have hit := ((h.nodes.starts.pull u env).apply (width.pull u env) hj).eq (hz.pull u env)
    exact hit.truthImplies ((h.tune.pull u env).line (hw.pull u env))
  have ends : TestTime x (fun i => (v i).prod (v i))
      (fun i j => (b i).w j = z i → (t i).test ((s i).l j) (w i)) := by
    refine TestTime.build _ pairs ?_
    intro U C _ word u j env hj
    have hit := ((h.nodes.chosen.pull u env).apply (width.pull u env) hj).eq (hz.pull u env)
    have knob := (h.knobs.pull u env).apply (width.pull u env) hj
    exact hit.truthImplies ((h.tune.pull u env).test knob (hw.pull u env))
  have fixed := (h.nodes.field.conj hw).eq hw
  have front := (h.nodes.front.apply hz).truthImplies ((misses.all sites).truthImplies fixed)
  exact front.truthAnd ((starts.all pairs).truthAnd (ends.all pairs))

#print axioms Andreev.Bit.SettingClock.auxTest

end Andreev.Bit
