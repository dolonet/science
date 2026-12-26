import Grid.SingleWall

/-! A deterministic segment inside a nondeterministic run.
A strict prefix has no accepting state. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

variable {S Γ A : Type} {M : System S Γ A} {s u v : Snapshot S Γ} {n t : ℕ}

inductive Follows (M : System S Γ A) : ℕ → Snapshot S Γ → Snapshot S Γ → Prop
  | nil (s) : Follows M 0 s s
  | cons {s t u n} (h : s.state ≠ M.accept) (he : ∀ c, M.next s c = t)
      (tail : Follows M n t u) : Follows M (n+1) s u

theorem Follows.one (h : s.state ≠ M.accept) (he : ∀ c, M.next s c = u) :
    Follows M 1 s u := .cons h he (.nil _)

theorem Follows.append (h : Follows M n s u) (g : Follows M t u v) : Follows M (n+t) s v := by
  induction h with
  | nil => simpa only [zero_add] using g
  | cons hh he _ ih => rw [Nat.succ_add]; exact .cons hh he (ih g)

theorem Follows.run (h : Follows M n s u) (c : A) (ha : M.accepts t u) :
    M.accepts (n+t) s := by
  induction h with
  | nil => simpa only [zero_add] using ha
  | cons _ he _ ih =>
    rw [Nat.succ_add,System.accepts]
    exact ⟨c,by rw [he]; exact ih ha⟩

theorem Follows.invert (h : Follows M n s u) (ha : M.accepts t s) :
    ∃ j, t = n+j ∧ M.accepts j u := by
  induction h generalizing t with
  | nil => exact ⟨t,(zero_add _).symm,ha⟩
  | cons hh he _ ih =>
    cases t with
    | zero => exact False.elim (hh ha)
    | succ t =>
      rw [System.accepts] at ha
      obtain ⟨c,hc⟩ := ha
      rw [he] at hc
      obtain ⟨j,hj,hg⟩ := ih hc
      exact ⟨j,by omega,hg⟩

end Grid.SingleTape
