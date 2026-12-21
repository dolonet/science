import OddClock
import SumDomain
import TopDigits

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)]
  {f : ∀ i, Numbering (F i)} {s d p : I → ℕ}
  {g : ∀ i, Layout (F i) (p i) (s i) (d i)}

private theorem Clock.startTime (h : Clock x f g) :
    WordTime x (fun i => marks (start (g i).H)) :=
  (WordTime.fixed x (marks 128)).mul h.width

private theorem Clock.locationTime (h : Clock x f g) {u : ∀ i, PackSite (d i)}
    (arg : ValueTime x (fun i => siteNumber (d i)) u) :
    ValueTime x f (fun i => location (g i).H (g i).θ (u i)) := by
  have residues : SizeTime x (fun _ => Numbering.fin 64) := WordTime.fixed x (marks 64)
  have word : WordTime x (fun i => marks (u i).1.val) := ValueTime.fst arg residues
  have level : WordTime x (fun i => marks (u i).2.val) := ValueTime.snd arg residues
  have coordinate := (h.startTime.add (word.mod h.width)).add (h.width.mul level)
  exact h.ops.add (h.ops.natCast coordinate) (h.ops.mul h.axis (h.ops.natCast (word.div h.width)))

private theorem Clock.reflectTime (h : Clock x f g) {a : ∀ i, F i}
    (arg : ValueTime x f a) :
    ValueTime x f (fun i => 3 * (start (g i).H : F i) - 1 - a i) := by
  have triple := h.ops.natCast ((WordTime.fixed x (marks 3)).mul h.startTime)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.ops.sub (h.ops.sub triple h.ops.one) arg

variable [∀ i, CharP (F i) (p i)]

private theorem Clock.inputAddressTime (h : Clock x f g) :
    MapTime x (fun i => Numbering.fin (s i)) f (fun i j => (g i).embed (.inl j)) := by
  refine MapTime.build _ (SizeTime.fin h.layout.bound) h.ops.size ?_
  intro J B _ y r a env arg
  have clock := h.pull r env
  have widen : ValueTime y (fun j => Numbering.fin (2 ^ d (r j)))
      (fun j => ⟨(a j).val, (a j).isLt.trans_le (g (r j)).fit⟩) := arg
  have site := clock.layout.rootSite widen
  have point := clock.locationTime site
  change ValueTime y (fun j => f (r j))
    (fun j => 3 * (start (g (r j)).H : F (r j)) - 1 -
      location (g (r j)).H (g (r j)).θ (rootSite (d (r j)) (a j).val))
  exact clock.reflectTime point

private theorem Clock.blockAddressTime (h : Clock x f g) :
    MapTime x (fun i => siteNumber (d i)) f (fun i j => (g i).embed (.inr j)) := by
  refine MapTime.build _ h.layout.siteSize h.ops.size ?_
  intro J B _ y r a env arg
  change ValueTime y (fun j => f (r j))
    (fun j => location (g (r j)).H (g (r j)).θ (a j))
  exact (h.pull r env).locationTime arg

theorem Clock.address (h : Clock x f g) :
    MapTime x (fun i => places (s i) (d i)) f (fun i j => (g i).embed j) :=
  MapTime.sumDom (SizeTime.fin h.layout.bound) h.layout.siteSize h.ops.size
    h.inputAddressTime h.blockAddressTime

#print axioms Andreev.OddPack.Clock.address

end Andreev.OddPack
