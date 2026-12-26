import Grid.ComplexityGridSAT
import Grid.WhiteProbability

/-! Theorem 16. The same row test works for all three search families
and both notions of translation invariance. Each implication is encoded
by its falsifying conjunction. Repeated variables are allowed. -/
namespace Grid.Complexity.Guard
open Finset Row Succinct

abbrev Step (m : ℕ) := Isolation.Term (Fin (m+3))
variable {m : ℕ}

def s (m : ℕ) : Fin (m+3) := 0
def r (m : ℕ) : Fin (m+3) := ⟨m+1,by omega⟩
def t (m : ℕ) : Fin (m+3) := Fin.last (m+2)
def interior (i : Fin m) : Fin (m+3) := ⟨i.val+1,by omega⟩

def fires (u : Step m) (x : Image (m+3)) :=
  (∀ i ∈ u.pos, x i = true) ∧ (∀ i ∈ u.neg, x i = false)

def possible (Q : Finset (Step m)) :=
  ∃ x : Image (m+3), x (s m) = true ∧ x (r m) = true ∧ x (t m) = false ∧
    ∀ u ∈ Q, ¬ fires u x

def test (Q : Finset (Step m)) : FunctionOn (m+3) := fun x =>
  x (t m) = true ∨ (∃ i, i ≠ s m ∧ x i = true ∧ x (s m) = false) ∨
    (x (s m) = true ∧ x (r m) = false) ∨ ∃ u ∈ Q, fires u x

def proper (Q : Finset (Step m)) := ∀ u ∈ Q, u.pos.Nonempty

theorem empty_rejected {Q : Finset (Step m)} (hp : proper Q) :
    ¬ test Q (blank _) := by
  rintro (ht|⟨_,_,hi,_⟩|⟨hs,_⟩|⟨u,hu,ha,_⟩)
  · contradiction
  · contradiction
  · contradiction
  · obtain ⟨i,hi⟩ := hp u hu
    have := ha i hi
    contradiction

theorem singles (Q : Finset (Step m)) (i : Fin (m+3)) : test Q (spike i) := by
  by_cases h : i = s m
  · subst i
    have hr : s m ≠ r m := by
      intro he
      have := congrArg Fin.val he
      simp [s,r] at this
    exact Or.inr (Or.inr (Or.inl (by simp [spike,hr])))
  · exact Or.inr (Or.inl ⟨i,h,by simp [spike],by simp [spike,h]⟩)

theorem missing {Q : Finset (Step m)} :
    possible Q ↔ ∃ x, black x ∧ ¬ test Q x := by
  constructor
  · rintro ⟨x,hs,hr,ht,ok⟩
    refine ⟨x,⟨_,hs⟩,?_⟩
    rintro (h|⟨_,_,_,h⟩|⟨_,h⟩|⟨u,hu,h⟩)
    · simp [ht] at h
    · simp [hs] at h
    · simp [hr] at h
    · exact ok u hu h
  · rintro ⟨x,⟨i,hi⟩,bad⟩
    have hs : x (s m) = true := by
      cases h : x (s m) with
      | true => rfl
      | false =>
        have ne : i ≠ s m := by rintro rfl; simp [hi] at h
        exact (bad (Or.inr (Or.inl ⟨i,ne,hi,h⟩))).elim
    refine ⟨x,hs,?_,?_,fun u hu h => bad (Or.inr (Or.inr (Or.inr ⟨u,hu,h⟩)))⟩
    · cases h : x (r m)
      · exact (bad (Or.inr (Or.inr (Or.inl ⟨hs,h⟩)))).elim
      · rfl
    · cases h : x (t m)
      · rfl
      · exact (bad (Or.inl h)).elim

theorem forced {Q : Finset (Step m)} (hp : proper Q) (h : ¬ possible Q) :
    ∀ x, test Q x ↔ black x := by
  intro x
  constructor
  · intro hx
    by_contra hb
    exact empty_rejected hp (((not_black_iff _).mp hb) ▸ hx)
  · intro hb
    by_contra he
    exact h (missing.mpr ⟨x,hb,he⟩)

theorem searches_iff {Q : Finset (Step m)} (hp : proper Q) (mode : Mode) :
    rowTable (test Q) ∈ Recognition.family (length (m+3)) mode ↔ ¬ possible Q := by
  rw [← search_equiv]
  constructor
  · intro h he
    obtain ⟨x,hx,hn⟩ := missing.mp he
    exact hn ((search_rigid mode h (empty_rejected hp) (singles Q) (Or.inl rfl) x).mpr hx)
  · intro h
    exact search_black (by omega) mode (forced hp h)

theorem dictionary_iff {Q : Finset (Step m)} (hp : proper Q) :
    Grid.Dictionary (cells (m+3)) (rowTable (test Q)) ↔ ¬ possible Q := by
  rw [← figure_equiv]
  constructor
  · intro h he
    obtain ⟨x,hs,hr,ht,ok⟩ := he
    have ht' : Trans x (ThreeSAT.slide x) := ThreeSAT.slide_trans ht
    have hb := black_of_trans ht' ⟨_,hs⟩
    have h₀ : ThreeSAT.slide x (s m) = false := by simp [ThreeSAT.slide,s]
    obtain ⟨i,hi⟩ := hb
    have ne : i ≠ s m := by intro e; rw [e,h₀] at hi; contradiction
    have hy : test Q (ThreeSAT.slide x) := Or.inr (Or.inl ⟨i,ne,hi,h₀⟩)
    have hx := (figureDict_iff _).mp h |>.2 _ _ ht'.symm hy
    rcases hx with h|⟨_,_,_,h⟩|⟨_,h⟩|⟨u,hu,h⟩
    · simp [ht] at h
    · simp [hs] at h
    · simp [hr] at h
    · exact ok u hu h
  · exact fun h => figureDict_black (forced hp h)

theorem invariance_iff {Q : Finset (Step m)} (hp : proper Q) :
    White.Closed (cells (m+3)) (rowTable (test Q)) ↔ ¬ possible Q := by
  rw [← dictionary_iff hp,dictionary_invariant (fun _ he =>
    mem_powerset.mp (rowTable_sub _ he))]
  have he : ∅ ∉ rowTable (test Q) := by
    have hb := (table_support (test Q) (blank _)).not.mpr (empty_rejected hp)
    simpa using hb
  exact ⟨fun h => ⟨he,h⟩,fun h => h.2⟩

end Grid.Complexity.Guard
