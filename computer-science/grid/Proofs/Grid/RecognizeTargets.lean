import Grid.RecognizeAccept

/-! All five targets share a single input language for each choice
of width or sign bounds. The single-figure problem is separate. -/
namespace Grid.Recognize
open Scan Physical Succinct SuccinctCost RectReader
variable {d B : ℕ} {n : Fin d → ℤ} {l : List (Raw (Fin d) B)}
variable {D : Tape (screen n) l} {F : Book D}
variable {r : Policy} {y : Goal} {b : Engine} {p : Program} {x : List Bool}


inductive Target
  | search (k : Complexity.Mode)
  | invariant
  | dictionary

def property (k : Target) : Goal := fun n l =>
  let X := screen n
  let Y := models X (input l)
  match k with
  | .search j => Y ∈ Recognition.family n j
  | .invariant => White.Closed X Y
  | .dictionary => Grid.Dictionary X Y

def figure : Goal := fun n l => IsFigure (screen n) (models (screen n) (input l))

def code (a : Method) : Target → Program
  | .search j => searchAt a j
  | .invariant => invAt a
  | .dictionary => dictAt a

def TargetLanguage (r : Policy) (k : Target) (x : List Bool) := Yes r (property k) x

theorem single (k : Target) (a : Method) (Y : Finset (Finset (Fin d → ℤ)))
    (h : Direct.Five x a n Y) (hy : Y = models (screen n) (input l)) :
    Direct.Verdict x (mode a) (code a k) (property k n l) := by
  subst Y
  cases k
  · exact h.1 _
  · exact h.2.1
  · exact h.2.2

theorem signed (k : Target) (p q : ℕ) :
    Agrees (signsAtMost p q) (mode (signedMethod p q)) (code (signedMethod p q) k)
      (property k) := by
  intro d B n l D F P _ hn ht
  simp only [signsAtMost,decide_eq_true_eq] at ht
  exact single _ _ _ ((Direct.upper hn P).1 p q ht) rfl

theorem pairs (k : Target) :
    Agrees (widthAtMost 2) .path (code (.inr .two) k) (property k) := by
  intro d B n l D F P _ hn ht
  simp only [widthAtMost,decide_eq_true_eq] at ht
  exact single k (.inr .two) _ ((Direct.upper hn P).2.1 ht) rfl

theorem general (r : Policy) (k : Target) :
    Agrees r .counterexample (code (.inr .general) k) (property k) := by
  intro d B n l D F P _ hn _
  exact single k (.inr .general) _ (Direct.upper hn P).2.2.1 rfl

theorem single_figure : Agrees anyWidth .plain figureProgram figure := by
  intro d B n l D F P _ hn _
  exact (Direct.upper hn P).2.2.2

theorem upper :
    (∀ k p q, Decision (signsAtMost p q) (mode (signedMethod p q))
      (code (signedMethod p q) k) (property k)) ∧
    (∀ k, Decision (widthAtMost 2) .path (code (.inr .two) k) (property k)) ∧
    (∀ k, Decision (widthAtMost 3) .counterexample (code (.inr .general) k) (property k)) ∧
    (∀ k, Decision anyWidth .counterexample (code (.inr .general) k) (property k)) ∧
    Decision anyWidth .plain figureProgram figure :=
  ⟨fun k p q => decide_all (signed k p q),fun k => decide_all (pairs k),
    fun k => decide_all (general _ k),fun k => decide_all (general _ k),decide_all single_figure⟩

end Grid.Recognize
