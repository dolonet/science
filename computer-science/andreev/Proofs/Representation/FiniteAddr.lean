import Retained
import KeptTime
import ImageNum
import OrbitSide

namespace Andreev.Bit

open Andreev.Network Andreev.Routing Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (E i)] [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {c : ∀ i, K i} {B : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {z : ∀ i, Numbering (K i)}
  {p : ∀ i, Retained (H i) (c i) (B i)}

/-- Read the finite addresses of the retained points in the field numbering. -/
theorem RetainTime.finiteAddr (time : RetainTime x v e z p) (field : FieldTime x z) :
    ∃ y : ∀ i, ↥(p i).F ↪ K i,
      MapTime x (fun i => (p i).rows) z (fun i a => y i a) ∧
      ∀ i (a : ↥(p i).F), a.val = some (y i a) ∧ y i a ≠ 0 ∧ y i a ≠ 1 ∧ y i a ≠ c i ∧
        tau 1 (y i a) ≠ y i a ∧ tau (c i) (y i a) ≠ y i a := by
  have good (i : I) (a : ↥(p i).F) : ∃ w : K i,
      a.val = some w ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ c i ∧ tau 1 w ≠ w ∧ tau (c i) w ≠ w :=
    (p i).good _ a.property
  choose addr spec using good
  let y (i : I) : ↥(p i).F ↪ K i :=
    ⟨addr i, fun a b eq => Subtype.ext ((spec i a).1.trans
      ((congrArg some eq).trans (spec i b).1.symm))⟩
  refine ⟨y, ?_, spec⟩
  refine MapTime.build _ time.rows field.size ?_
  intro J C _ u s a env arg
  have located := (time.addr.pull s env).apply (field.size.option.pull s env) arg
  have finite : ValueTime u (fun j => (z (s j)).option) (fun j => some (y (s j) (a j))) :=
    WordTime.congr located (fun _ => rfl) (fun j =>
      congrArg (fun w => marks ((z (s j)).option.rank w).val) (spec (s j) (a j)).1)
  exact finite.ofSome

#print axioms RetainTime.finiteAddr

end Andreev.Bit
