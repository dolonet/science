import FieldArithmetic
import SymbolNumber
import OrbitWord

namespace Andreev.Bit

private def unitNumber : Numbering Unit := Numbering.ofEquiv finOneEquiv

private def optionSum (V : Type) : Option V ≃ Unit ⊕ V :=
  (Equiv.optionEquivSumPUnit V).trans (Equiv.sumComm V Unit)

/-- Use address zero for infinity and shift every field address by one. -/
def Numbering.option {V : Type} (e : Numbering V) : Numbering (Option V) :=
  Numbering.ofEquiv ((unitNumber.sum e).elem.trans (optionSum V).symm)

@[simp] theorem Numbering.option_size {V : Type} (e : Numbering V) :
    e.option.size = 1 + e.size := rfl

@[simp] theorem Numbering.rank_none {V : Type} (e : Numbering V) :
    (e.option.rank none).val = 0 := by
  change ((unitNumber.sum e).rank (Sum.inl ())).val = 0
  rw [Numbering.rank_inl]
  rfl

@[simp] theorem Numbering.rank_some {V : Type} (e : Numbering V) (v : V) :
    (e.option.rank (some v)).val = 1 + (e.rank v).val :=
  Numbering.rank_inr unitNumber e v

section OptionTime

variable {I : Type*} {A B : Type} [Fintype A] {x : I → List A}
  {V : I → Type} {e : ∀ i, Numbering (V i)} {a : ∀ i, V i}
  {v : ∀ i, Option (V i)}

theorem SizeTime.option (sz : SizeTime x e) : SizeTime x (fun i => (e i).option) :=
  WordTime.add (WordTime.fixed x (marks 1)) sz

theorem ValueTime.some (ha : ValueTime x e a) :
    ValueTime x (fun i => (e i).option) (fun i => Option.some (a i)) := by
  simpa only [ValueTime, Numbering.rank_some] using WordTime.add (WordTime.fixed x (marks 1)) ha

theorem ValueTime.none : ValueTime x (fun i => (e i).option) (fun _ => Option.none) := by
  simpa only [ValueTime, Numbering.rank_none] using WordTime.fixed x (marks 0)

theorem ValueTime.ofSome
    (ha : ValueTime x (fun i => (e i).option) (fun i => Option.some (a i))) :
    ValueTime x e a := by
  have h := WordTime.sub ha (WordTime.fixed x (marks 1))
  simpa only [ValueTime, Numbering.rank_some, Nat.add_sub_cancel_left] using h

theorem ValueTime.some_iff :
    ValueTime x (fun i => (e i).option) (fun i => Option.some (a i)) ↔ ValueTime x e a :=
  ⟨ValueTime.ofSome, ValueTime.some⟩

/-- Dispatch on the option tag and supply the unshifted address to the some branch. -/
theorem ValueTime.optionCases [Fintype B] {y : I → List B}
    (hv : ValueTime x (fun i => (e i).option) v)
    (noneCase : WordTime (fun j : {i // v i = Option.none} => x j.val) (fun j => y j.val))
    (someCase :
      ValueTime (fun j : (i : I) × {a : V i // v i = Option.some a} => x j.1)
          (fun j => e j.1) (fun j => j.2.val) →
        WordTime (fun j : (i : I) × {a : V i // v i = Option.some a} => x j.1)
          (fun j => y j.1)) :
    WordTime x y := by
  let u := fun i => optionSum (V i) (v i)
  have he : SizeTime x (fun _ => unitNumber) := WordTime.fixed x (marks 1)
  have hu : ValueTime x (fun i => unitNumber.sum (e i)) u := hv
  refine hu.sumCases he (fun _ => ?_) (fun ha => ?_)
  · have hn (j : (i : I) × {a : Unit // u i = Sum.inl a}) : v j.1 = Option.none := by
      exact (optionSum (V j.1)).injective j.2.property
    exact noneCase.reindex (fun j => ⟨j.1, hn j⟩)
  · let J := (i : I) × {a : V i // u i = Sum.inr a}
    let S := (i : I) × {a : V i // v i = Option.some a}
    let toSome (j : J) : S :=
      ⟨j.1, j.2.val, (optionSum (V j.1)).injective j.2.property⟩
    let fromSome (j : S) : J :=
      ⟨j.1, j.2.val, congrArg (optionSum (V j.1)) j.2.property⟩
    exact (someCase (ha.reindex fromSome)).reindex toSome

end OptionTime

section Field

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}

theorem FieldTime.turn (field : FieldTime x e) {a : ∀ i, K i}
    (ha : ValueTime x e a) {v : ∀ i, Option (K i)}
    (hv : ValueTime x (fun i => (e i).option) v) :
    ValueTime x (fun i => (e i).option) (fun i => Andreev.Word.turn (a i) (v i)) := by
  classical
  refine hv.optionCases ?_ ?_
  · exact (field.zero.some.reindex (fun j : {i // v i = none} => j.val)).congr
      (fun _ => rfl) (fun j => by simp [j.property, Andreev.Word.turn])
  · intro hs
    let J := (i : I) × {z : K i // v i = some z}
    let s (j : J) := j.1
    have hf : FieldTime (fun j => x (s j)) (fun j => e (s j)) :=
      ⟨field.size.reindex s, field.plus.reindex s, field.times.reindex s⟩
    have harg := ha.reindex s
    have hnum := hf.pow harg (WordTime.fixed (fun j => x (s j)) (marks 2))
    have htau := hf.div hnum (hf.sub harg hs)
    refine (ValueTime.cond (hs.eq harg) ValueTime.none htau.some).congr (fun _ => rfl) ?_
    intro j
    simp only [s, j.2.property]
    by_cases hj : j.2.val = a j.1
    · simp [Andreev.Word.turn, (truthBit_iff _).mpr hj, hj, s]
    · have hfalse : truthBit (j.2.val = a j.1) = false :=
        Bool.eq_false_iff.mpr (fun ht => hj ((truthBit_iff _).mp ht))
      simp [Andreev.Word.turn, Andreev.CubicFiber.tau, hfalse, hj, s]

theorem FieldTime.step (field : FieldTime x e) {c : ∀ i, K i} (hc : ValueTime x e c)
    {b : I → Bool} (hb : WordTime x (fun i => [b i])) {v : ∀ i, Option (K i)}
    (hv : ValueTime x (fun i => (e i).option) v) :
    ValueTime x (fun i => (e i).option) (fun i => Andreev.Word.step (c i) (b i) (v i)) :=
  field.turn (ValueTime.cond hb hc field.one) hv

end Field

#print axioms Numbering.option
#print axioms Numbering.option_size
#print axioms Numbering.rank_none
#print axioms Numbering.rank_some
#print axioms SizeTime.option
#print axioms ValueTime.some
#print axioms ValueTime.none
#print axioms ValueTime.ofSome
#print axioms ValueTime.some_iff
#print axioms ValueTime.optionCases
#print axioms FieldTime.turn
#print axioms FieldTime.step

end Andreev.Bit
