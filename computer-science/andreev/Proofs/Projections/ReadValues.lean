import BooleanChecks
import SumWires

namespace Andreev.VNP

open scoped Classical

variable {X I A B : Type} {u : X → I → Bool} {s t : ℕ} {a : X → A} {b : X → B}

def Reads (u : X → I → Bool) (s : ℕ) (a : X → A) : Prop :=
  ∀ j, Checks u s (fun x => a x = j)

theorem Reads.pair (h : Reads u s a) (k : Reads u t b) :
    Reads u (s + t + 1) (fun x => (a x, b x)) := by
  rintro ⟨j, l⟩
  exact ((h j).and (k l)).congr (fun _ => by simp only [Prod.mk.injEq])

theorem Reads.test [Fintype A] (h : Reads u s a) (p : A → Prop) :
    Checks u (1 + Fintype.card A * (s + 3)) (fun x => p (a x)) := by
  have check (j : A) : Checks u (s + 1 + 1) (fun x => a x = j ∧ p j) :=
    (h j).and (Checks.const (p j))
  exact (Checks.any check).congr (fun x => by
    constructor
    · rintro ⟨j, rfl, hj⟩
      exact hj
    · intro hx
      exact ⟨a x, rfl, hx⟩)

theorem Reads.map [Fintype A] (h : Reads u s a) (f : A → B) :
    Reads u (1 + Fintype.card A * (s + 3)) (fun x => f (a x)) :=
  fun j => h.test (fun i => f i = j)

theorem Reads.pull {Y J : Type} {v : Y → J → Bool} (h : Reads u s a) (e : Y → X)
    (r : I → J) (hr : ∀ y i, v y (r i) = u (e y) i) :
    Reads v s (fun y => a (e y)) :=
  fun j => (h j).pull e r hr

theorem Reads.const (k : A) : Reads u 1 (fun _ => k) :=
  fun j => Checks.const (k = j)

theorem Reads.mono (h : Reads u s a) (e : s ≤ t) : Reads u t a :=
  fun j => (h j).mono e

#print axioms Reads.pair
#print axioms Reads.test
#print axioms Reads.map
#print axioms Reads.pull
#print axioms Reads.const
#print axioms Reads.mono

end Andreev.VNP
