import Grid.RegisterProcedure

/-! Composition for sequential reads. Each loop has a fixed body
using one additional scalar register for its iteration number. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical
open Scan (Engine Fold)
variable {e : Engine}

variable {C : Context ι} {f g : ι → Step} {v : ι → Bool} {n : ι → ℕ}

theorem Test.expression (h : Test C v) : ∃ p : Expr, ∀ i, p.test (C i) = v i := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun i => ?_⟩
  simp only [Expr.test,hp]; cases v i <;> rfl

def indexed (C : Context ι) (n : ι → ℕ) : Context (Σ i, Fin (n i)) :=
  fun i => (C i.1).push i.2.val

theorem Have.indexed {x : ι → ℕ} (h : Have C x) (n : ι → ℕ) :
    Have (Register.indexed C n) (fun i => x i.1) :=
  (h.restrict (fun i : Σ j, Fin (n j) => i.1)).push (fun i => i.2.val)

theorem index (C : Context ι) (n : ι → ℕ) :
    Have (indexed C n) (fun i => i.2.val) := Have.slot 0

namespace Runs
theorem congr (h : Runs e C f) (he : ∀ i, f i = g i) : Runs e C g := (funext he : f = g) ▸ h

theorem bit (h : Test C v) : Runs e C (fun i => ReaderStep.bit (v i)) := by
  obtain ⟨p,hp⟩ := h.expression
  exact ⟨.base p,fun i => by simp only [Procedure.eval,hp]⟩

theorem flip (h : Runs e C f) : Runs e C (fun i w => (!(f i w).1,(f i w).2)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.flip p,fun i => by simp only [Procedure.eval,hp]⟩

theorem fork (w : Bool) (h : Runs e C f) (t : Runs e C g) :
    Runs e C (fun i => ReaderStep.join w (f i) (g i)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := t
  exact ⟨.fork w p q,fun i => by simp only [Procedure.eval,hp,hq]⟩

theorem branch (hc : Test C v) (h : Runs e C f) (t : Runs e C g) :
    Runs e C (fun i => if v i then f i else g i) := by
  obtain ⟨c,he⟩ := hc.expression
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := t
  exact ⟨.branch c p q,fun i => by simp only [Procedure.eval,he,hp,hq]⟩

theorem many (a : Fold) (hn : Have C n) (u : ∀ i, Fin (n i) → Step)
    (h : Runs e (indexed C n) (fun z => u z.1 z.2)) :
    Runs e C (fun i => ReaderStep.loop a (u i) (n i) le_rfl) := by
  obtain ⟨pn,en⟩ := hn
  obtain ⟨p,hp⟩ := h
  refine ⟨.many a pn p,fun i => ?_⟩
  refine (congrArg (fun m => ReaderStep.loop a (fun j : Fin m =>
    p.eval ((C i).push j.val)) m le_rfl) (en i)).trans ?_
  dsimp only
  have he : (fun j : Fin (n i) => p.eval ((C i).push j.val)) = u i :=
    funext fun j => hp ⟨i,j⟩
  rw [he]

end Runs
end Grid.Register
