import PacketSets
import TuneClock
import ApplySetting

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)} {t : ∀ i, Tune (q i)}
  (h : PacketClock x v f k b g) (ht : TuneClock x f k t)

theorem PacketClock.symbol {p : ∀ i, V i} {d c : ∀ i, F i}
    (hp : ValueTime x v p) (hd : ValueTime x f d) (hc : ValueTime x f c) :
    ValueTime x k (fun i => siteSymbol (g i) (b i) (t i) (p i) (d i, c i)) := by
  have ops := h.field.ext
  have point := h.point.apply ops.size hp
  have slope := ops.nodalSlope h.front point
  have value := ops.nodalValue h.back point
  simpa only [siteSymbol, planeMap_apply] using
    ops.add (ops.mul value (h.field.lift hc))
      (ops.mul ht.beta (ops.mul slope (h.field.lift hd)))

theorem PacketClock.coordinates {p : ∀ i, V i} {d c : ∀ i, F i}
    (hp : ValueTime x v p) {z : ∀ i, K i} (hz : ValueTime x k z)
    (eq : ∀ i, z i = siteSymbol (g i) (b i) (t i) (p i) (d i, c i)) :
    ValueTime x f d ∧ ValueTime x f c := by
  have size := h.field.base.size
  have test : TestTime x (fun i => (f i).prod (f i))
      (fun i pair => siteSymbol (g i) (b i) (t i) (p i) pair = z i) := by
    refine TestTime.build _ (size.prod size) ?_
    intro J B _ y s pair env hpair
    have width := size.pull s env
    have sym := (h.pull s env).symbol (ht.pull s env) (hp.pull s env)
      (hpair.fst width) (hpair.snd width)
    exact sym.eq (hz.pull s env)
  have coordinates := test.unique (size.prod size) fun i pair => by
    rw [eq i]
    exact (site_inj (g i) (b i) (t i) (p i)).eq_iff
  exact ⟨coordinates.fst size, coordinates.snd size⟩

#print axioms Andreev.Bit.PacketClock.symbol
#print axioms Andreev.Bit.PacketClock.coordinates

end Andreev.Bit
