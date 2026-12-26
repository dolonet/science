import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Section 7. Row searches and dictionaries

Rows are indexed from 0. A mask is a partial assignment on natural offsets with
a prescribed first cell. An allowed start implies that every prescribed cell
fits. The three modes are R (any nonempty list of starts), S (all feasible
starts), and I (all starts and no internal gaps in the mask). A DNF term is a
consistent partial assignment, including the empty assignment.
-/

namespace Grid.Complexity

abbrev Image (n : ℕ) := Fin n → Bool
abbrev FunctionOn (n : ℕ) := Image n → Prop
abbrev Term (n : ℕ) := Fin n → Option Bool

variable {n : ℕ}

def Holds (A : Term n) (x : Image n) : Prop :=
  ∀ i c, A i = some c → x i = c

def fill (A : Term n) (defaultBit : Bool) : Image n :=
  fun i => (A i).getD defaultBit

theorem holds_fill (A : Term n) (b : Bool) : Holds A (fill A b) := by
  intro i c hi
  simp [fill, hi]

theorem holds_fullTerm (x y : Image n) :
    Holds (fun i => some (x i)) y ↔ y = x := by
  constructor
  · intro h
    exact funext fun i => h i _ rfl
  · rintro rfl i b hi
    exact Option.some.inj hi

def DNF (f : FunctionOn n) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ t : Fin r → Term n, ∀ x, f x ↔ ∃ j, Holds (t j) x

inductive Mode where
  | R
  | S
  | I
  deriving DecidableEq

def Fits (n : ℕ) (p : ℕ → Option Bool) (s : ℕ) : Prop :=
  ∀ j, p j ≠ none → s + j < n

def Dense (p : ℕ → Option Bool) : Prop :=
  ∀ i j, i ≤ j → p j ≠ none → p i ≠ none

structure Rule (n : ℕ) (mode : Mode) where
  pattern : ℕ → Option Bool
  first : pattern 0 ≠ none
  starts : ℕ → Prop
  hasStart : ∃ s, starts s
  valid : ∀ s, starts s → Fits n pattern s
  complete : mode ≠ .R → ∀ s, Fits n pattern s → starts s
  dense : mode = .I → Dense pattern

variable {mode : Mode}

def Rule.term (p : Rule n mode) (s : ℕ) : Term n :=
  fun i => if s ≤ i.val then p.pattern (i.val - s) else none

def Rule.accepts (p : Rule n mode) (x : Image n) : Prop :=
  ∃ s, p.starts s ∧ Holds (p.term s) x

def Search (mode : Mode) (f : FunctionOn n) : Prop :=
  ∃ p : Rule n mode, ∀ x, f x ↔ p.accepts x

def Dictionary (mode : Mode) (f : FunctionOn n) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ p : Fin r → Rule n mode, ∀ x, f x ↔ ∃ j, (p j).accepts x

theorem Rule.start_bound (p : Rule n mode) {s : ℕ} (h : p.starts s) : s < n := by
  simpa using p.valid s h 0 p.first

theorem Rule.cell (p : Rule n mode) (s j : ℕ) (h : s + j < n) :
    p.term s ⟨s+j,h⟩ = p.pattern j := by
  simp [Rule.term]

theorem Rule.nonempty (p : Rule n mode) : ∃ x, p.accepts x := by
  obtain ⟨s,hs⟩ := p.hasStart
  exact ⟨_,s,hs,holds_fill (p.term s) false⟩

theorem Rule.rebase (p : Rule n mode) {s : ℕ} (hs : p.starts s)
    (t : ℕ) (h : ∀ i c, p.term s i = some c → c = true) :
    ∀ i c, p.term t i = some c → c = true := by
  intro i c hi
  unfold term at hi
  split at hi
  · have hh := p.valid s hs (i.val - t) (by simp [hi])
    apply h ⟨_,hh⟩
    rwa [p.cell]
  · contradiction

/-- A fixed full-screen term supplies a single rule in any mode satisfying
the density requirement. -/
def screen (mode : Mode) (A : Term (n+1)) (h₀ : A 0 ≠ none)
    (h₁ : A (Fin.last n) ≠ none)
    (hd : mode = .I → ∀ i, A i ≠ none) : Rule (n+1) mode where
  pattern j := if hj : j < n+1 then A ⟨j,hj⟩ else none
  first := by simpa using h₀
  starts s := s = 0
  hasStart := ⟨0,rfl⟩
  valid := by
    rintro _ rfl j hj
    by_cases h : j < n+1
    · simpa using h
    · simp [h] at hj
  complete := by
    intro _ s hs
    have h := hs n (by simpa [Fin.last] using h₁)
    omega
  dense := by
    intro hm i j hij hj
    by_cases h : j < n+1
    · have h' : i < n+1 := by omega
      simpa [h'] using hd hm ⟨i,h'⟩
    · simp [h] at hj

theorem screen_accepts (mode : Mode) (A : Term (n+1)) (h₀ h₁ hd) (x : Image (n+1)) :
    (screen mode A h₀ h₁ hd).accepts x ↔ Holds A x := by
  have hh : (screen mode A h₀ h₁ hd).term 0 = A := by
    funext i
    simp [Rule.term, screen, i.isLt]
  constructor
  · rintro ⟨s,hs,h⟩
    have he : s = 0 := hs
    rwa [he,hh] at h
  · intro h
    exact ⟨0,rfl,by rwa [hh]⟩

def exactRule (mode : Mode) (x : Image (n+1)) : Rule (n+1) mode :=
  screen mode (fun i => some (x i)) (by simp) (by simp) (by simp)

theorem exactRule_iff (mode : Mode) (x y : Image (n+1)) :
    (exactRule mode x).accepts y ↔ y = x := by
  rw [exactRule, screen_accepts, holds_fullTerm]

end Grid.Complexity

