import Grid.PhysicalCompile

/-! Running the deterministic small-space cases on an explicitly
enumerated grid, with their actual point-query and control bounds. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

open SignedMono
variable {E : Tape (screen n) l}

def Decides (D : Tape X l) (p : Plan X B k) (P : Prop) :=
  (p.answer D = true ↔ P) ∧ p.live ≤ k ∧ p.nodes ≤ (B+4)^k ∧
    p.moves D ≤ (B+4)^k * (2*d*k*tapeSize D)

theorem decide_plain (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program) {P : Prop}
    (h : plainScan E p = true ↔ P) : Decides E (plain F p) P :=
  ⟨by rw [plain_read hn,h],plan_cost _ _⟩

theorem figure (hn : ∀ i, 1 ≤ n i) (F : Book E) :
    Decides E (plain F figureProgram) (IsFigure (screen n) (models (screen n) (input l))) :=
  decide_plain hn F _ (figure_list E)

theorem monochrome (hn : ∀ i, 1 ≤ n i) (F : Book E)
    {p : Polarity} (hp : OneSign p (prune (input l))) :
    let X := screen n
    let Y := models X (input l)
    (∀ m, Decides E (plain F (monoSearch p m)) (Y ∈ Recognition.family n m)) ∧
      Decides E (plain F (monoInvariant p)) (White.Closed X Y) ∧
      Decides E (plain F (.both rejectsBlank (monoInvariant p))) (Grid.Dictionary X Y) := by
  obtain ⟨ha,hb,hc⟩ := one_sign_list E hp
  exact ⟨fun m => decide_plain hn F _ (ha m),decide_plain hn F _ hb,decide_plain hn F _ hc⟩

end Grid.Physical
