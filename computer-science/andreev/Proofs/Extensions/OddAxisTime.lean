import OddClock
import FieldAxis
import TruthLoops

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] {f : ∀ i, Numbering (F i)}
  {p T : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, CharP (F i) (p i)]

/-- Select zero at height one and otherwise the first field element outside the prime field. -/
theorem axis_time (h : FieldTime x f) (prime : WordTime x (fun i => marks (p i)))
    (height : WordTime x (fun i => marks (T i)))
    (enough : ∀ i, T i = 1 ∨ p i < Fintype.card (F i)) :
    ∃ θ : ∀ i, F i, ValueTime x f θ ∧ ∀ i, Axis (T i) (θ i) := by
  let good (i : I) (a : F i) :=
    (T i = 1 ∧ a = 0) ∨ (T i ≠ 1 ∧ ∀ j : Fin (p i), (j.val : F i) ≠ a)
  have test : TestTime x f good := by
    refine TestTime.build good h.size ?_
    intro J B _ y s a env arg
    have single := (env.trans (height.reindex s)).equal (WordTime.fixed y (marks 1))
    have single := WordTime.ofDecide single
    have zero := arg.eq (h.pull s env).zero
    have outside : WordTime y (fun j => [truthBit (∀ k : Fin (p (s j)), (k.val : F (s j)) ≠ a j)]) := by
      refine WordTime.forallIndex (e := fun j => Numbering.fin (p (s j)))
        (fun j k => (k.val : F (s j)) ≠ a j) (env.trans (prime.reindex s)) ?_
      intro K C _ z r k ctx idx
      have cast := ((h.pull s env).pull r ctx).natCast
        (show WordTime z (fun l => marks (k l).val) from idx)
      exact (cast.eq (arg.pull r ctx)).truthNot
    exact (single.truthAnd zero).truthOr (single.truthNot.truthAnd outside)
  have existsGood (i : I) : ∃ a : F i, good i a := by
    by_cases single : T i = 1
    · exact ⟨0, Or.inl ⟨single, rfl⟩⟩
    have lt := (enough i).resolve_left single
    have nonsurj : ¬ Function.Surjective (fun j : Fin (p i) => (j.val : F i)) := by
      intro surj
      have le := Fintype.card_le_of_surjective _ surj
      rw [Fintype.card_fin] at le
      exact (not_le_of_gt lt) le
    obtain ⟨a, ha⟩ := not_forall.mp nonsurj
    exact ⟨a, Or.inr ⟨single, fun j eq => ha ⟨j, eq⟩⟩⟩
  refine ⟨_, test.first h.size existsGood, ?_⟩
  intro i
  rcases (f i).first_spec (good i) (existsGood i) with single | ⟨_, outside⟩
  · exact Or.inl single
  · apply axis_of_outside (p := p i)
    rintro ⟨z, eq⟩
    apply outside ⟨z.val, ZMod.val_lt z⟩
    rw [← map_natCast (ZMod.castHom (dvd_refl (p i)) (F i)), ZMod.natCast_zmod_val]
    exact eq

#print axioms Andreev.OddPack.axis_time

end Andreev.OddPack
