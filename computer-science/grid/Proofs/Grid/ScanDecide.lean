import Grid.ScanStrategy

/-! Raw-list recognition. Plain and Horn scans require no external
choices. Path scans and negative certificates have distinct alphabets. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}
open Signed SignedMono
open Complexity (Mode)

def plainScan (d : Tape X l) (p : Program) := directRead d p .plain ()
def hornScan (d : Tape X l) (p : Program) (k : SignedHorn.Kind) := directRead d p (.horn k) ()

theorem raw_compute (d : Tape X l) {p : Program} {b : Engine} {P : Prop}
    (h : Computes p b X (prune (input l)) P) : accepts d p b ↔ sense b P :=
  (accepts_iff d p b).trans h.2

theorem plain_result (d : Tape X l) {p : Program} {P : Prop}
    (h : Computes p .plain X (prune (input l)) P) : plainScan d p = true ↔ P :=
  (fixed_ticket d p .plain () (by intro a; cases a; rfl)).trans (raw_compute d h)

theorem horn_result (d : Tape X l) (p : Program) (k : SignedHorn.Kind) :
    hornScan d p k = true ↔ accepts d p (.horn k) :=
  fixed_ticket d p (.horn k) () (by intro a; cases a; rfl)

theorem figure_list (d : Tape X l) :
    plainScan d figureProgram = true ↔ IsFigure X (models X (input l)) := by
  rw [← (raw_correct d.listing).2.1]
  exact plain_result d (whole_figure (raw_correct d.listing).1)

variable {n : ι → ℤ}

theorem mixed_list (d : Tape (screen n) l) {k : Signed.Case} (hw : k.width (prune (input l))) :
    let b := Case.engine k
    let X := screen n
    let Y := models X (input l)
    (∀ m, accepts d (recognize k m) b ↔ sense b (Y ∈ Recognition.family n m)) ∧
      (accepts d (invariant k) b ↔ sense b (White.Closed X Y)) ∧
      (accepts d (dictionary k) b ↔ sense b (Grid.Dictionary X Y)) := by
  obtain ⟨hc,he,_⟩ := raw_correct d.listing
  dsimp only
  rw [← he]
  obtain ⟨h₁,h₂,h₃⟩ := mixed hc hw
  exact ⟨fun m => raw_compute d (h₁ m),raw_compute d h₂,raw_compute d h₃⟩

theorem one_sign_list (d : Tape (screen n) l) {p : Polarity} (hp : OneSign p (prune (input l))) :
    let X := screen n
    let Y := models X (input l)
    (∀ m, plainScan d (monoSearch p m) = true ↔ Y ∈ Recognition.family n m) ∧
      (plainScan d (monoInvariant p) = true ↔ White.Closed X Y) ∧
      (plainScan d (.both rejectsBlank (monoInvariant p)) = true ↔ Grid.Dictionary X Y) := by
  obtain ⟨hc,he,_⟩ := raw_correct d.listing
  dsimp only
  rw [← he]
  obtain ⟨h₁,h₂,h₃⟩ := one_sign hc hp
  exact ⟨fun m => plain_result d (h₁ m),plain_result d h₂,plain_result d h₃⟩

end Grid.Scan
