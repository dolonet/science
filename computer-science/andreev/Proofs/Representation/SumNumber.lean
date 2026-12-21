import Numbering

namespace Andreev.Bit

variable {V W : Type}

@[simp] theorem Numbering.rank_inl (e : Numbering V) (f : Numbering W) (v : V) :
    ((e.sum f).rank (Sum.inl v)).val = (e.rank v).val := by
  change (finSumFinEquiv (Sum.inl (e.rank v)) : Fin (e.size + f.size)).val = _
  rw [finSumFinEquiv_apply_left]
  rfl

@[simp] theorem Numbering.rank_inr (e : Numbering V) (f : Numbering W) (w : W) :
    ((e.sum f).rank (Sum.inr w)).val = e.size + (f.rank w).val := by
  change (finSumFinEquiv (Sum.inr (f.rank w)) : Fin (e.size + f.size)).val = _
  rw [finSumFinEquiv_apply_right]
  rfl

theorem Numbering.rank_sum_lt_left (e : Numbering V) (f : Numbering W) (u : V ⊕ W) :
    decide (((e.sum f).rank u).val < e.size) = u.isLeft := by
  cases u with
  | inl v => simp [(e.rank v).isLt]
  | inr w => simp [Nat.not_lt.mpr (Nat.le_add_right e.size (f.rank w).val)]

section Time

variable {I : Type*} {A B : Type} [Fintype A]
  {V W : I → Type} {x : I → List A}
  {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}
  {v : ∀ i, V i} {w : ∀ i, W i} {u : ∀ i, V i ⊕ W i}

theorem SizeTime.sum (he : SizeTime x e) (hf : SizeTime x f) :
    SizeTime x (fun i => (e i).sum (f i)) :=
  WordTime.add he hf

theorem ValueTime.inl (hv : ValueTime x e v) :
    ValueTime x (fun i => (e i).sum (f i)) (fun i => Sum.inl (v i)) := by
  simpa only [ValueTime, Numbering.rank_inl] using hv

theorem ValueTime.inr (he : SizeTime x e) (hw : ValueTime x f w) :
    ValueTime x (fun i => (e i).sum (f i)) (fun i => Sum.inr (w i)) := by
  simpa only [ValueTime, Numbering.rank_inr] using WordTime.add he hw

theorem ValueTime.ofInl
    (hv : ValueTime x (fun i => (e i).sum (f i)) (fun i => Sum.inl (v i))) :
    ValueTime x e v := by
  simpa only [ValueTime, Numbering.rank_inl] using hv

theorem ValueTime.ofInr (he : SizeTime x e)
    (hw : ValueTime x (fun i => (e i).sum (f i)) (fun i => Sum.inr (w i))) :
    ValueTime x f w := by
  have h := WordTime.sub hw he
  simpa only [ValueTime, Numbering.rank_inr, Nat.add_sub_cancel_left] using h

/-- The left summand occupies exactly the addresses below its size. -/
theorem ValueTime.isLeft (he : SizeTime x e)
    (hu : ValueTime x (fun i => (e i).sum (f i)) u) :
    WordTime x (fun i => [(u i).isLeft]) := by
  simpa only [Numbering.rank_sum_lt_left] using WordTime.lt hu he

/-- Dispatch to computations on the two families of inputs carrying their respective
summand values. Each branch can use the polynomial-time rank of its summand value. -/
theorem ValueTime.sumCases [Fintype B] {y : I → List B} (he : SizeTime x e)
    (hu : ValueTime x (fun i => (e i).sum (f i)) u)
    (left :
      ValueTime (fun j : (i : I) × {a : V i // u i = Sum.inl a} => x j.1)
          (fun j => e j.1) (fun j => j.2.val) →
        WordTime (fun j : (i : I) × {a : V i // u i = Sum.inl a} => x j.1)
          (fun j => y j.1))
    (right :
      ValueTime (fun j : (i : I) × {b : W i // u i = Sum.inr b} => x j.1)
          (fun j => f j.1) (fun j => j.2.val) →
        WordTime (fun j : (i : I) × {b : W i // u i = Sum.inr b} => x j.1)
          (fun j => y j.1)) :
    WordTime x y := by
  let L := (i : I) × {a : V i // u i = Sum.inl a}
  let R := (i : I) × {b : W i // u i = Sum.inr b}
  have hl : ValueTime (fun j : L => x j.1) (fun j => e j.1) (fun j => j.2.val) := by
    apply ValueTime.ofInl (f := fun j : L => f j.1)
    exact (WordTime.reindex hu (fun j : L => j.1)).congr (fun _ => rfl)
      (fun j => by rw [j.2.property])
  have hr : ValueTime (fun j : R => x j.1) (fun j => f j.1) (fun j => j.2.val) := by
    apply ValueTime.ofInr (WordTime.reindex he (fun j : R => j.1))
    exact (WordTime.reindex hu (fun j : R => j.1)).congr (fun _ => rfl)
      (fun j => by rw [j.2.property])
  have toLeft (j : {i // (u i).isLeft = true}) : {k : L // k.1 = j.val} := by
    have hj := j.property
    cases h : u j.val with
    | inl a => exact ⟨⟨j.val, a, h⟩, rfl⟩
    | inr b => simp [h] at hj
  have toRight (j : {i // (u i).isLeft = false}) : {k : R // k.1 = j.val} := by
    have hj := j.property
    cases h : u j.val with
    | inl a => simp [h] at hj
    | inr b => exact ⟨⟨j.val, b, h⟩, rfl⟩
  refine (hu.isLeft he).cases ?_ ?_
  · exact ((left hl).reindex (fun j => (toLeft j).val)).congr
      (fun j => congrArg x (toLeft j).property) (fun j => congrArg y (toLeft j).property)
  · exact ((right hr).reindex (fun j => (toRight j).val)).congr
      (fun j => congrArg x (toRight j).property) (fun j => congrArg y (toRight j).property)

end Time

#print axioms Numbering.rank_inl
#print axioms Numbering.rank_inr
#print axioms Numbering.rank_sum_lt_left
#print axioms SizeTime.sum
#print axioms ValueTime.inl
#print axioms ValueTime.inr
#print axioms ValueTime.ofInl
#print axioms ValueTime.ofInr
#print axioms ValueTime.isLeft
#print axioms ValueTime.sumCases

end Andreev.Bit
