import PacketSymbol
import SettingClock
import PacketEquiv
import TapeBelow
import WordArith

namespace Andreev.Bit

open Andreev.Subfield Matrix

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}
  [∀ i, DecidableEq (K i)] {t : ∀ i, Tune (q i)}
  {M : ∀ i, Matrix (V i) (V i) (F i)} {s : ∀ i, Setting (b i) (g i) (t i) (M i)}

variable [Fintype A]

theorem PacketClock.count (h : PacketClock x v f k b g) :
    WordTime x (fun i => marks (g i).A.card) := by
  have square : WordTime x (fun i => marks ((v i).size * (v i).size)) :=
    h.sites.prod h.sites
  refine (h.field.length.mul square).congr (fun _ => rfl) ?_
  intro i
  rw [(g i).size, ← Fintype.card_congr (v i).elem, Fintype.card_fin, pow_two]

theorem PacketClock.positive (_h : PacketClock x v f k b g) (i : I) :
    0 < (g i).A.card := by
  rw [(g i).size]
  exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (q i).length)
    (Nat.pow_pos (a i).pos)

/-- Recover the first reading at every site from the polynomial's coefficient tape. -/
theorem SettingClock.inverse (h : SettingClock x v f k s)
    {d : ∀ i, V i → F i} {Z : ∀ i, DG29.TraceControls.Poly (K i) (g i).A.card}
    (hz : MapTime x (fun i => Numbering.fin (g i).A.card) k (fun i j => (Z i).val.coeff j.val))
    (eq : ∀ i j, (Z i).val.eval ((a i).x j) =
      siteSymbol (g i) (b i) (t i) j (d i j, (M i *ᵥ d i) j)) :
    MapTime x v f d := by
  have size (i : I) : (g i).A.card = (g i).A.card - 1 + 1 :=
    (Nat.sub_add_cancel (h.nodes.positive i)).symm
  have degree := h.nodes.count.sub (WordTime.fixed x (marks 1))
  have eval := h.nodes.field.ext.evaluateRows h.nodes.sites degree h.nodes.point
    ((tapeBelow size Z).mpr hz)
  have read : MapTime x v k (fun i j => (Z i).val.eval ((a i).x j)) := eval
  refine MapTime.build d h.nodes.sites h.nodes.field.base.size ?_
  intro U C _ w u p env hp
  have nodes := h.nodes.pull u env
  have value := (read.pull u env).apply nodes.field.ext.size hp
  exact (nodes.coordinates (h.tune.pull u env) hp value (fun j => eq (u j) (p j))).1

#print axioms Andreev.Bit.PacketClock.count
#print axioms Andreev.Bit.PacketClock.positive
#print axioms Andreev.Bit.SettingClock.inverse

end Andreev.Bit
