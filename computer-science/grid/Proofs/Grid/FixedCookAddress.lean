import Grid.FiniteRange
import Grid.LanguageBudget

/-! Transform a tableau to lists of raw literals using exactly
the numbering and order of the finite reduction. -/
namespace Grid.FixedCook
open Complexity.CookTableau MatchCost FiniteProgram
open FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]
variable {q a r T B : ℕ}

def paint {δ : Type} (e : δ → ℕ) (C : WideCNF δ) : WideCNF ℕ :=
  C.map (List.map (renameLit e))

theorem paint_append {δ : Type} (e : δ → ℕ) (C D : WideCNF δ) :
    paint e (C ++ D) = paint e C ++ paint e D := List.map_append _ _ _

theorem paint_each {δ : Type} (e : δ → ℕ) (n : ℕ)
    (F : Fin n → WideCNF δ) (G : ℕ → WideCNF ℕ)
    (h : ∀ i, paint e (F i) = G i.val) :
    paint e (each n F) = (List.range n).bind G := by
  rw [← List.map_coe_finRange, List.map_bind]
  simp only [paint,each,List.bind_map]
  congr 1; exact funext h

theorem finite_bind {δ : Type} (l : List δ) (g : α → δ → List β)
    (h : ∀ i, Realized (fun x => g x i)) : Realized (fun x => l.bind (g x)) := by
  induction l with
  | nil => exact const []
  | cons i l ih => exact (h i).append ih

def state (q i s : ℕ) := s + q*i
def head (q T B i p : ℕ) := (T+1)*q + (p+B*i)
def cell (q a T B i p s : ℕ) :=
  ((T+1)*q+(T+1)*B) + ((s+a*p)+(B*a)*i)
def choice (q a r T B i k : ℕ) :=
  ((T+1)*q+(T+1)*B) + ((T+1)*(B*a)+(k+r*i))

def tag (v : Variables q a r T B) := (variableNumber q a r T B v).val

@[simp] theorem tag_state (i : Fin (T+1)) (s : Fin q) :
    tag (@stateVar q a r T B i s) = state q i.val s.val := by rfl
@[simp] theorem tag_head (i : Fin (T+1)) (p : Fin B) :
    tag (@headVar q a r T B i p) = head q T B i.val p.val := by rfl
@[simp] theorem tag_cell (i : Fin (T+1)) (p : Fin B) (s : Fin a) :
    tag (@tapeVar q a r T B i p s) = cell q a T B i.val p.val s.val := by rfl
@[simp] theorem tag_choice (i : Fin T) (k : Fin r) :
    tag (@choiceVar q a r T B i k) = choice q a r T B i.val k.val := by rfl

end Grid.FixedCook
