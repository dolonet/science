import Grid.ComplexityGridMin
import Mathlib.Data.Fintype.Card

namespace Grid.Tripartite
open Finset
variable {ι V : Type} [Fintype V] [DecidableEq V]

abbrev Word (ι : Type) := ι → Bool
abbrev Term (ι : Type) := ι → Option Bool

def Holds (t : Term ι) (x : Word ι) : Prop :=
  ∀ i c, t i = some c → x i = c

def Below (x y : Word ι) : Prop := ∀ i, x i = true → y i = true

theorem Below.trans {x y z : Word ι} (h : Below x y) (k : Below y z) : Below x z :=
  fun i hx => k i (h i hx)

def ceilingTerm (y : Word ι) : Term ι :=
  fun i => if y i = false then some false else none

theorem ceiling_holds (x y : Word ι) : Holds (ceilingTerm y) x ↔ Below x y := by
  constructor
  · intro h i hx
    by_cases hy : y i = false
    · have h' := h i false (by simp [ceilingTerm, hy])
      simp [hx] at h'
    · simpa only [Bool.not_eq_false] using hy
  · intro h i c hc
    by_cases hy : y i = false
    · have hc' : false = c := by simpa [ceilingTerm, hy] using hc
      subst c
      by_cases hx : x i = false
      · exact hx
      · have ht : x i = true := by simpa only [Bool.not_eq_false] using hx
        have hytrue := h i ht
        rw [hy] at hytrue
        contradiction
    · simp [ceilingTerm, hy] at hc

def maximalWord (t : Term ι) : Word ι := fun i => decide (t i ≠ some false)

theorem maximal_holds (t : Term ι) : Holds t (maximalWord t) := by
  intro i c hc
  cases c <;> simp [maximalWord, hc]

theorem below_maximal {t : Term ι} {x : Word ι} (h : Holds t x) : Below x (maximalWord t) := by
  intro i hx
  simp only [maximalWord, decide_eq_true_eq]
  intro hc
  have he := h i false hc
  simp [hx] at he

def CoverBudget (sets : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ O ⊆ sets, O.card ≤ k ∧ ∀ v : V, ∃ S ∈ O, v ∈ S

def PartialDNF (Positive Allowed : Word ι → Prop) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ f : Fin r → Term ι, ∀ x,
    (Positive x → ∃ j, Holds (f j) x) ∧ ((∃ j, Holds (f j) x) → Allowed x)

def positive (point : V → Word ι) (x : Word ι) : Prop := ∃ v, x = point v

def allowed (sets : Finset (Finset V)) (cap : Finset V → Word ι) (x : Word ι) : Prop :=
  ∃ S ∈ sets, Below x (cap S)

/-- Allender et al., Lemma 3.1, in its budget form. -/
theorem partial_from_cover {sets : Finset (Finset V)} {point : V → Word ι}
    {cap : Finset V → Word ι} {k : ℕ}
    (incidence : ∀ S ∈ sets, ∀ v, v ∈ S ↔ Below (point v) (cap S)) :
    CoverBudget sets k ↔ PartialDNF (positive point) (allowed sets cap) k := by
  classical
  constructor
  · rintro ⟨O, hO, hk, cover⟩
    let e := Fintype.equivFin (↑O : Type _)
    refine ⟨Fintype.card (↑O : Type _), by simpa using hk,
      fun i => ceilingTerm (cap (e.symm i).val), ?_⟩
    intro x
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨S, hS, hv⟩ := cover v
      refine ⟨e ⟨S, hS⟩, ?_⟩
      dsimp only
      rw [e.symm_apply_apply]
      exact (ceiling_holds ..).mpr ((incidence S (hO hS) v).mp hv)
    · rintro ⟨i, hi⟩
      exact ⟨_, hO (e.symm i).property, (ceiling_holds ..).mp hi⟩
  · rintro ⟨r, hr, f, hf⟩
    have find (i : Fin r) : ∃ S ∈ sets, Below (maximalWord (f i)) (cap S) :=
      (hf _).2 ⟨i, maximal_holds _⟩
    choose S hS hbelow using find
    refine ⟨univ.image S, ?_, card_image_le.trans (by simpa using hr), ?_⟩
    · intro A hA
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact hS i
    · intro v
      obtain ⟨i, hi⟩ := (hf (point v)).1 ⟨v, rfl⟩
      exact ⟨S i, mem_image_of_mem _ (mem_univ i),
        (incidence _ (hS i) v).mpr ((below_maximal hi).trans (hbelow i))⟩

end Grid.Tripartite
