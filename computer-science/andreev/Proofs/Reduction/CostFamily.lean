import CostChoice
import CostChain
import CostPrograms

namespace Andreev.Cost

open Andreev.Network DG285.ProgramCost

private theorem forbidden_rows {n L t : ℕ} (f : Fin L → Fin n) (r : Fin L → Fin t → Fin n) :
    ∃ c : RawCircuit n (n + 1 + L * (t + 1)), ∀ x, c.accepted x ↔
      ∀ j, ¬ (x (f j) = true ∧ ∀ i, x (r j i) = true) := by
  induction L with
  | zero =>
    rw [zero_mul, Nat.add_zero]
    obtain ⟨c, hc⟩ := start_true n
    exact ⟨c, fun x => ⟨fun _ j => Fin.elim0 j, fun _ => hc x⟩⟩
  | succ L ih =>
    obtain ⟨c, hc⟩ := ih (fun j => f j.castSucc) (fun j => r j.castSucc)
    obtain ⟨d, hd⟩ := forbid c (f (Fin.last L)) (r (Fin.last L))
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    refine ⟨d, fun x => ?_⟩
    rw [hd, hc]
    exact ⟨fun h => Fin.lastCases h.2 h.1,
      fun h => ⟨fun j => h j.castSucc, h (Fin.last L)⟩⟩

theorem choice_circuit {L t w : ℕ} (a : Choice L t w) :
    ∃ c : RawCircuit (L + t*w) (L + t*w + 1 + L*(t+1)),
      ∀ x, c.accepted x ↔ allowed a x :=
  forbidden_rows (flag t w) (fun j i => cell L i (a j i))

theorem choice_family {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset K} {s k L t w : ℕ} {T : Table S s} (hu : Universal T k)
    (room : L + t*w + 1 + L*(t+1) ≤ s) :
    Nonempty (Family T k (Choice L t w)) := by
  refine realize_family hu (le_trans (Nat.le_succ _) ((Nat.le_add_right _ _).trans room)) allowed allowed_injective
    allowed_zero (fun a => ⟨_, room, choice_circuit a⟩)

#print axioms choice_circuit
#print axioms choice_family

end Andreev.Cost
