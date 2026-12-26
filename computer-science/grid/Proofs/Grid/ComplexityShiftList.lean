import Grid.ComplexityRecognition

/-! # Appendix A. A duplicate test on an uninitialized index array

Logical array addresses are the feasible shifts. The inverse table stores
one-based positions in the occupied prefix of the list. Neither array
needs initialization. Arbitrary initial contents are quantified over.
-/

namespace Grid.ShiftList
variable {α : Type} [DecidableEq α]

structure Store (α : Type) where
  size : ℕ
  key : ℕ → α
  pos : α → ℕ

namespace Store

def Good (s : Store α) := ∀ j, 1 ≤ j → j ≤ s.size → s.pos (s.key j) = j

def Seen (s : Store α) (v : α) := ∃ j, 1 ≤ j ∧ j ≤ s.size ∧ s.key j = v

def check (s : Store α) (v : α) : Bool :=
  decide (1 ≤ s.pos v) && decide (s.pos v ≤ s.size) && decide (s.key (s.pos v) = v)

theorem check_iff {s : Store α} (hs : s.Good) (v : α) :
    s.check v = true ↔ s.Seen v := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hq⟩,he⟩
    exact ⟨_,hp,hq,he⟩
  · rintro ⟨j,hp,hq,rfl⟩
    rw [hs j hp hq]
    exact ⟨⟨hp,hq⟩,rfl⟩

def append (s : Store α) (v : α) : Store α :=
  ⟨s.size+1,Function.update s.key (s.size+1) v, Function.update s.pos v (s.size+1)⟩

theorem append_good {s : Store α} {v : α} (hs : s.Good) (hn : ¬s.Seen v) :
    (s.append v).Good := by
  intro j hp hq
  change j ≤ s.size+1 at hq
  by_cases he : j = s.size+1
  · simp [append,he]
  · have hj : j ≤ s.size := by omega
    have hk : s.key j ≠ v := fun h => hn ⟨j,hp,hj,h⟩
    simp [append, he, hk, hs j hp hj]

theorem append_seen (s : Store α) (v u : α) :
    (s.append v).Seen u ↔ u = v ∨ s.Seen u := by
  constructor
  · rintro ⟨j,hp,hq,he⟩
    change j ≤ s.size+1 at hq
    by_cases hj : j = s.size+1
    · exact Or.inl (by simpa [append,hj] using he.symm)
    · exact Or.inr ⟨j,hp,by omega,by simpa [append,hj] using he⟩
  · rintro (rfl|⟨j,hp,hq,he⟩)
    · exact ⟨s.size+1,by omega, le_rfl,by simp [append]⟩
    · have h : j ≠ s.size+1 := by omega
      exact ⟨j,hp,hq.trans (Nat.le_succ _),by simpa [append,h] using he⟩

def validate (ok : α → Bool) : Store α → List α → Bool
  | _, [] => true
  | s, v :: l => ok v && !(s.check v) && validate ok (s.append v) l

theorem validate_iff (ok : α → Bool) (s : Store α) (hs : s.Good) (l : List α) :
    s.validate ok l = true ↔ l.Nodup ∧ ∀ v ∈ l, ok v = true ∧ ¬ s.Seen v := by
  induction l generalizing s with
  | nil => simp [validate]
  | cons v l ih =>
    rw [validate,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,ne_eq,check_iff hs,List.nodup_cons]
    constructor
    · rintro ⟨⟨hv,hn⟩,hl⟩
      obtain ⟨hd,h⟩ := (ih _ (append_good hs hn)).mp hl
      refine ⟨⟨fun hm => (h v hm).2 ((append_seen ..).mpr (Or.inl rfl)),hd⟩,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨hv,hn⟩
      · exact ⟨(h u hu).1,fun hh => (h u hu).2 ((append_seen ..).mpr (Or.inr hh))⟩
    · rintro ⟨⟨hn,hd⟩,h⟩
      have hv := h v (List.mem_cons_self ..)
      refine ⟨hv,(ih _ (append_good hs hv.2)).mpr ⟨hd,?_⟩⟩
      intro u hu
      have hh := h u (List.mem_cons_of_mem _ hu)
      refine ⟨hh.1,fun h => ?_⟩
      rcases (append_seen ..).mp h with rfl|he
      · exact hn hu
      · exact hh.2 he

theorem uninitialized (key : ℕ → α) (pos : α → ℕ) (ok : α → Bool) (l : List α) :
    validate ok ⟨0,key,pos⟩ l = true ↔ l.Nodup ∧ ∀ v ∈ l, ok v = true := by
  have g : Good ⟨0,key,pos⟩ := by intro j h h'; exact False.elim (Nat.not_succ_le_zero _ (h.trans h'))
  have nh (v : α) : ¬Seen ⟨0,key,pos⟩ v := by
    rintro ⟨j,h,h',_⟩
    exact Nat.not_succ_le_zero _ (h.trans h')
  simp [validate_iff ok _ g,nh]

end Store
end Grid.ShiftList

