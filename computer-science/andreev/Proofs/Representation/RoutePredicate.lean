import WalkIndex
import MeetTime
import RouteTable

namespace Andreev.Bit

open Andreev.Word

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V W U : I → Type} {v : ∀ i, Numbering (V i)} {w : ∀ i, Numbering (W i)}
  {u : ∀ i, Numbering (U i)} {a : ∀ i, V i × W i → U i}

theorem MapTime.swapDom (ha : MapTime x (fun i => (v i).prod (w i)) u a)
    (hv : SizeTime x v) (hw : SizeTime x w) (hu : SizeTime x u) :
    MapTime x (fun i => (w i).prod (v i)) u (fun i p => a i (p.2,p.1)) := by
  refine MapTime.build _ (hw.prod hv) hu ?_
  intro J B _ y s p env arg
  have n := hv.pull s env
  exact (ha.pull s env).apply (hu.pull s env) ((arg.snd n).pair (arg.fst n) (hw.pull s env))

theorem WordTime.truthOr {p q : I → Prop} (hp : WordTime x (fun i => [truthBit (p i)]))
    (hq : WordTime x (fun i => [truthBit (q i)])) :
    WordTime x (fun i => [truthBit (p i ∨ q i)]) := by
  refine (hp.truthNot.truthAnd hq.truthNot).truthNot.congr (fun _ => rfl) ?_
  intro i
  exact congrArg (fun z => [truthBit z]) (propext (by tauto : ¬ (¬p i ∧ ¬q i) ↔ p i ∨ q i))

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {L : I → ℕ} {t : ∀ i, ShortFamily (K i) (L i)}
  {f g : ∀ i, Option (K i) × Option (K i) → K i}

def RouteTime (x : I → List A) (e : ∀ i, Numbering (K i))
    (r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))) : Prop :=
  TestTime x (fun i => ((e i).option.prod (e i).option).prod (e i).option)
    (fun i p => p.2 ∈ r i p.1.1 p.1.2)

theorem RouteTime.pull {J : Type*} {B : Type} {y : J → List B}
    {r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))} (h : RouteTime x e r)
    (s : J → I) (env : WordTime y (fun j => x (s j))) :
    RouteTime y (fun j => e (s j)) (fun j => r (s j)) := TestTime.pull h s env

theorem RouteTime.apply {r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))}
    (h : RouteTime x e r) (n : SizeTime x e) {a b z : ∀ i, Option (K i)}
    (ha : ValueTime x (fun i => (e i).option) a)
    (hb : ValueTime x (fun i => (e i).option) b)
    (hz : ValueTime x (fun i => (e i).option) z) :
    WordTime x (fun i => [truthBit (z i ∈ r i (a i) (b i))]) :=
  by
    unfold RouteTime at h
    have ht := h.apply ((ha.pair hb n.option).pair hz n.option)
    exact ht

theorem FieldTime.joinTrails (field : FieldTime x e)
    (hc : ValueTime x e (fun i => (t i).c)) (hw : WordsTime x e (fun i => (t i).w))
    (hf : MapTime x (fun i => (e i).option.prod (e i).option) e f)
    (hg : MapTime x (fun i => (e i).option.prod (e i).option) e g) :
    RouteTime x e (fun i a b => trail (t i).c a ((t i).w (f i (a,b))) ∪
      trail (t i).c b ((t i).w (g i (b,a)))) := by
  have n := field.size.option
  refine TestTime.build _ ((n.prod n).prod n) ?_
  intro J B _ y s p env hp
  have fld := field.pull s env
  have size := fld.size.option
  have pair := hp.fst size
  have z := hp.snd size
  have a := pair.fst size
  have b := pair.snd size
  have left := (hf.pull s env).apply fld.size pair
  have right := (hg.pull s env).apply fld.size (b.pair a size)
  have tl := fld.inTrail (hc.pull s env) (hw J s _ env left) a z
  have tr := fld.inTrail (hc.pull s env) (hw J s _ env right) b z
  refine (tl.truthOr tr).congr (fun _ => rfl) ?_
  intro j
  simp only [Finset.mem_union]

#print axioms MapTime.swapDom
#print axioms WordTime.truthOr
#print axioms RouteTime
#print axioms RouteTime.pull
#print axioms RouteTime.apply
#print axioms FieldTime.joinTrails

end Andreev.Bit
