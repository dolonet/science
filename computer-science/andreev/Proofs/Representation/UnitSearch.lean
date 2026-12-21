import TraceValues
import OrbitTables

namespace Andreev.Bit

open Andreev.PowerTest Multiplicative

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} [∀ i, Field (E i)] {z : ∀ i, Numbering (E i)}
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)} {g : ∀ i, (E i)ˣ}
  {q : I → ℕ} {a b : ∀ i, E i}

private def fieldCandidate (i : I) (v : E i) : Prop :=
  v ≠ 0 ∧
    ((((g i : E i) ^ q i = (g i : E i)) ∧ v ^ q i = v) ∨
      (((g i : E i) ^ q i = (g i : E i)⁻¹) ∧ v ^ q i = v⁻¹)) ∧
    b i = a i * (v + v⁻¹)

private theorem fieldCandidateTime (f : FieldTime x z)
    (order : WordTime x (fun i => marks (q i)))
    (anchor : ValueTime x z (fun i => (g i : E i)))
    (ha : ValueTime x z a) (hb : ValueTime x z b) :
    TestTime x z (fieldCandidate (g := g) (q := q) (a := a) (b := b)) := by
  refine TestTime.build _ f.size ?_
  intro J B _ w s v env hv
  have fld := f.pull s env
  have exp := env.trans (order.reindex s)
  have gen := anchor.pull s env
  have genPow := fld.pow gen exp
  have vPow := fld.pow hv exp
  have vInv := fld.inv hv
  have split := (genPow.eq gen).truthAnd (vPow.eq hv)
  have nonsplit := (genPow.eq (fld.inv gen)).truthAnd (vPow.eq vInv)
  have trace := (hb.pull s env).eq (fld.mul (ha.pull s env) (fld.add hv vInv))
  exact (hv.eq fld.zero).truthNot.truthAnd ((split.truthOr nonsplit).truthAnd trace)

theorem FieldTime.localUnit (f : FieldTime x z)
    (order : WordTime x (fun i => marks (q i)))
    (anchor : ValueTime x z (fun i => (g i : E i)))
    (ha : ValueTime x z a) (hb : ValueTime x z b) :
    WordTime x (fun i => [truthBit (∃ u : (E i)ˣ,
      SameAction (q i) (g i) u ∧ b i = a i * ((u : E i) + ↑(u⁻¹ : (E i)ˣ)))]) := by
  refine ((fieldCandidateTime f order anchor ha hb).any f.size).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun p => [truthBit p])
  apply propext
  constructor
  · rintro ⟨v, hne, h⟩
    refine ⟨Units.mk0 v hne, ?_⟩
    simpa only [SameAction, Units.val_inv_eq_inv_val, Units.val_mk0] using h
  · rintro ⟨u, h⟩
    refine ⟨(u : E i), u.ne_zero, ?_⟩
    simpa only [SameAction, Units.val_inv_eq_inv_val] using h

theorem FieldTime.nontrivialUnit (f : FieldTime x z)
    (order : WordTime x (fun i => marks (q i)))
    (anchor : ValueTime x z (fun i => (g i : E i)))
    (ha : ValueTime x z a) (hb : ValueTime x z b) (char : CharTime x z χ) :
    WordTime x (fun i => [truthBit (∃ u : (E i)ˣ,
      (SameAction (q i) (g i) u ∧ b i = a i * ((u : E i) + ↑(u⁻¹ : (E i)ˣ))) ∧
        toAdd (χ i u) ≠ 0)]) := by
  let base := fieldCandidate (g := g) (q := q) (a := a) (b := b)
  have baseTime : TestTime x z base := fieldCandidateTime f order anchor ha hb
  have test : TestTime x z (fun i v => base i v ∧ charValue (χ i) v ≠ 0) := by
    refine TestTime.build _ f.size ?_
    intro J B _ w s v env hv
    have zero := WordTime.fixed w (marks (colorNum.rank 0).val)
    have label := (char.pull s env).apply hv
    exact ((baseTime.pull s env).apply hv).truthAnd
      (label.eq (b := fun _ => 0) zero).truthNot
  refine (test.any f.size).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun p => [truthBit p])
  apply propext
  constructor
  · rintro ⟨v, ⟨hne, h⟩, hchar⟩
    let u : (E i)ˣ := Units.mk0 v hne
    refine ⟨u, ?_, ?_⟩
    · simpa only [u, SameAction, Units.val_inv_eq_inv_val, Units.val_mk0] using h
    · simpa only [← charValue_unit (χ i) u] using hchar
  · rintro ⟨u, h, hchar⟩
    refine ⟨(u : E i), ⟨u.ne_zero, ?_⟩, ?_⟩
    · simpa only [SameAction, Units.val_inv_eq_inv_val] using h
    · simpa only [charValue_unit] using hchar

#print axioms FieldTime.localUnit
#print axioms FieldTime.nontrivialUnit

end Andreev.Bit
